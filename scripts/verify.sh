#!/usr/bin/env bash
# Independent verification of the formalization.
#
#   bash scripts/verify.sh   # about 5 minutes once the Mathlib cache is in place
#
# Every stage runs and reports PASS or FAIL on its own; the exit status is 0 only if all pass.
#
# 1. Build the library (`lake build`).
# 2. Source scan. The list of occurrences of `sorry`, `admit`, `native_decide`,
#    `implemented_by`, `unsafe`, `opaque` and `extern` in the library sources is informational
#    (comments and docstrings are included; stages 3 and 4 are the authoritative checks).
#    An `axiom` declaration or a kernel-related option is an error.
# 3. `#print axioms` of the main statements: only `propext`, `Classical.choice`, `Quot.sound`.
# 4. Axiom audit of every declaration of every project module (`scripts/AxiomAudit.lean`), and
#    module coverage: the modules in the import closure of the root `BLBC` must be exactly the
#    source files under `BLBC/` together with the root. Stage 6 takes its module list from
#    the source tree, so no module can be left out by the way `BLBC.lean` lists its imports.
# 5. Specification guards (`scripts/Guards.lean`): consequences of the main statements that
#    must survive refactoring.
# 6. Kernel replay of every project module, the root included (Lean's own kernel, from the
#    .olean files), one module per process. The number of input entries for each module
#    must equal the number audited in stage 4.
# 7. Export of the full dependency closure of the three main statements (Mathlib included),
#    checked by `nanoda`, an independent type checker written in Rust, which only accepts the
#    three axioms above and prints the statements it checked.
#
# Stage 6 runs the procedure of the toolchain's `leanchecker` (`src/lean/LeanChecker.lean`,
# `replayFromImports`), copied into `scripts/Replay.lean` and restricted to one module.
# `leanchecker BLBC` would select the same modules (the root and everything below it), but on
# this toolchain a `leanchecker` process that replays more than one module crashes with a
# segmentation fault (exit status 139), whatever `LEAN_NUM_THREADS` is.
#
# All tools ship with the Lean toolchain pinned in `lean-toolchain`.
set -uo pipefail
cd "$(dirname "$0")/.."

TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
STATEMENTS="BLBC.big_line_big_clique BLBC.island_theorem BLBC.common_neighborhood"
MAIN_THMS="BLBC.Audit.big_line_big_clique_mathlib BLBC.Audit.island_theorem_mathlib BLBC.Audit.common_neighborhood_mathlib"
STANDARD="depends on axioms: [propext, Classical.choice, Quot.sound]"

# The project's modules, from the source tree: the root and every file under BLBC/.
{ echo BLBC; find BLBC -name '*.lean' | sed 's/\.lean$//; s|/|.|g'; } | LC_ALL=C sort > "$TMP/modules.src"

indent() { sed 's/^/   /'; }

build() {
  if ! lake build > "$TMP/build.log" 2>&1; then
    indent < "$TMP/build.log"
    return 1
  fi
  # Lake prints one notice per file that Mathlib is designed for the module system.
  grep -E "^(warning|error)" "$TMP/build.log" | grep -v "designed for use with the module system" | indent
  tail -n 1 "$TMP/build.log" | indent
}

scan() {
  echo "   informational, comments included:"
  grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|opaque|extern" BLBC/ BLBC.lean | indent \
    || echo "   no occurrences"
  if grep -rnE "^\s*(private\s+|protected\s+)?axiom\s|skipKernelTC|debug\.skip|set_option\s+(debug|trace\.Kernel)" BLBC/ BLBC.lean | indent; then
    echo "   axiom declaration or kernel-related option found"
    return 1
  fi
  echo "   no axiom declarations or kernel-related options"
}

main_axioms() {
  {
    echo "import BLBC"
    for t in $STATEMENTS $MAIN_THMS; do echo "#print axioms $t"; done
  } > "$TMP/Axioms.lean"
  lake env lean "$TMP/Axioms.lean" > "$TMP/axioms.out" 2>&1
  local rc=$?
  indent < "$TMP/axioms.out"
  [ $rc -eq 0 ] || return 1
  # Exactly one line per statement, each with exactly the three standard axioms.
  [ "$(wc -l < "$TMP/axioms.out")" -eq 6 ] || return 1
  for t in $STATEMENTS $MAIN_THMS; do
    grep -qxF "'$t' $STANDARD" "$TMP/axioms.out" || { echo "   unexpected result for $t"; return 1; }
  done
}

audit() {
  lake env lean scripts/AxiomAudit.lean > "$TMP/audit.out" 2>&1
  local rc=$?
  grep -v "^module " "$TMP/audit.out" | indent
  if [ $rc -ne 0 ] || ! grep -q "^PASS " "$TMP/audit.out"; then rc=1; fi
  awk '$1 == "module" {print $2}' "$TMP/audit.out" | LC_ALL=C sort > "$TMP/modules.audit"
  if diff "$TMP/modules.src" "$TMP/modules.audit" > "$TMP/modules.diff"; then
    echo "   $(wc -l < "$TMP/modules.src") modules: the root and every source file under BLBC/," \
      "equal to the import closure of BLBC"
  else
    echo "   the source tree (<) and the import closure of BLBC (>) differ:"
    indent < "$TMP/modules.diff"
    rc=1
  fi
  return $rc
}

guards() {
  lake env lean scripts/Guards.lean > "$TMP/guards.out" 2>&1
  local rc=$?
  indent < "$TMP/guards.out"
  [ $rc -eq 0 ] || return 1
  [ "$(grep -c "^PASS " "$TMP/guards.out")" -eq 4 ] || return 1
}

replay() {
  local m
  : > "$TMP/replay.out"
  while read -r m; do
    if ! lake env lean --run scripts/Replay.lean "$m" < /dev/null > "$TMP/replay.one" 2>&1; then
      indent < "$TMP/replay.one"
      echo "   replay of $m failed"
      return 1
    fi
    cat "$TMP/replay.one" >> "$TMP/replay.out"
  done < "$TMP/modules.src"
  sed -nE 's/^(.*): ([0-9]+) replay inputs$/\1 \2/p' "$TMP/replay.out" | LC_ALL=C sort > "$TMP/replay.counts"
  awk '$1 == "module" {print $2, $3}' "$TMP/audit.out" 2>/dev/null | LC_ALL=C sort > "$TMP/audit.counts"
  if ! diff "$TMP/replay.counts" "$TMP/audit.counts" > "$TMP/counts.diff"; then
    echo "   input entries per module, supplied to replay (<) and audited in stage 4 (>), differ:"
    indent < "$TMP/counts.diff"
    return 1
  fi
  indent < "$TMP/replay.counts"
  echo "   $(wc -l < "$TMP/replay.counts") modules," \
    "$(awk '{s += $2} END {print s}' "$TMP/replay.counts") entries supplied to kernel replay;" \
    "counts equal to stage 4"
}

nanoda() {
  # shellcheck disable=SC2086
  lake env leanexport BLBC.Audit -- $MAIN_THMS > "$TMP/export.ndjson" || return 1
  cat > "$TMP/nanoda.json" <<EOF
{
  "export_file_path": "$TMP/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": [$(printf '"%s",' $MAIN_THMS | sed 's/,$//')],
  "pp_to_stdout": true,
  "pp_options": {"all": false, "explicit": false, "universes": false, "notation": true,
                 "proofs": false, "indent": 2, "width": 100},
  "declar_sep": "\n\n",
  "print_success_message": true
}
EOF
  lake env nanoda_bin "$TMP/nanoda.json" > "$TMP/nanoda.out" 2>&1
  local rc=$?
  cat "$TMP/nanoda.out"
  [ $rc -eq 0 ] || return 1
  grep -qE "Checked [0-9]+ declarations with no errors" "$TMP/nanoda.out" || return 1
}

LABELS=()
RESULTS=()
FAILED=0
stage() {
  echo "== $1"
  if "$2"; then
    RESULTS+=("PASS")
  else
    RESULTS+=("FAIL")
    FAILED=1
    echo "   FAIL"
  fi
  LABELS+=("$1")
}

stage "1. lake build" build
if [ $FAILED -eq 0 ]; then
  stage "2. source scan" scan
  stage "3. axioms of the main statements" main_axioms
  stage "4. axiom audit of every declaration, module coverage" audit
  stage "5. specification guards" guards
  stage "6. kernel replay of every module" replay
  stage "7. nanoda (independent kernel, full dependency closure)" nanoda
else
  echo "   the build failed; the remaining stages were not run"
fi

echo "== summary"
for i in "${!LABELS[@]}"; do
  echo "   ${RESULTS[$i]}  ${LABELS[$i]}"
done
if [ $FAILED -ne 0 ]; then
  echo "== FAILED"
  exit 1
fi
echo "== all checks passed"
