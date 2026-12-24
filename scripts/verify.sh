#!/usr/bin/env bash
# Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
# SPDX-License-Identifier: Apache-2.0

# Independent verification of the formalization.
#
#   bash scripts/verify.sh
#
# A build failure stops the run. Once the build passes, each later stage reports independently.
# The exit status is zero only if all seven stages pass.
#
# The BLBC library comprises the root and the modules under BLBC/. Challenge and Solution
# are separate build targets. Run scripts/verify-palomar.sh for their Comparator check.
#
# 1. Build BLBC, Challenge and Solution (`lake build`).
# 2. Source scan. The list of occurrences of `sorry`, `admit`, `native_decide`,
#    `implemented_by`, `unsafe`, `opaque` and `extern` in the library and Solution is informational
#    (comments and docstrings are included; stages 3 and 4 are the authoritative checks).
#    Matches for axiom declarations or kernel options fail the scan, as do read errors.
# 3. `#print axioms` of the main statements: only `propext`, `Classical.choice`, `Quot.sound`.
# 4. Audit every BLBC library declaration (`scripts/AxiomAudit.lean`) and check
#    module coverage. The BLBC modules reachable from the root must be exactly the
#    source files under `BLBC/` together with the root. Stage 6 takes its module list from
#    the source tree, so no module can be left out by the way `BLBC.lean` lists its imports.
# 5. Specification guards (`scripts/Guards.lean`): consequences of the main statements that
#    must survive refactoring.
# 6. Kernel replay of the BLBC library including the root (Lean's own kernel, from the
#    .olean files), one module per process. The number of input entries for each module
#    must equal the number audited in stage 4.
# 7. Export of the full dependency closure of the three main statements (Mathlib included),
#    checked by `nanoda`, an independent type checker written in Rust, which only accepts the
#    three axioms above and prints the statements it checked.
#
# Stage 6 adapts the procedure of the toolchain's `leanchecker` (`src/lean/LeanChecker.lean`,
# `replayFromImports`). It replays all local entries against the normal module imports.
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

PALOMAR="BLBC.Palomar.big_line_big_clique BLBC.Palomar.island_theorem BLBC.Palomar.common_neighborhood"

# Enumerate the BLBC library independently of the root module's imports.
{ echo BLBC; find BLBC -name '*.lean' | sed 's/\.lean$//; s|/|.|g'; } | LC_ALL=C sort > "$TMP/modules.src"

indent() { sed 's/^/   /'; }

build() {
  if ! lake build > "$TMP/build.log" 2>&1; then
    indent < "$TMP/build.log"
    return 1
  fi
  # Challenge has three intentional statement placeholders.
  grep -E "^(warning|error)" "$TMP/build.log" | indent
  tail -n 1 "$TMP/build.log" | indent
}

scan() {
  local -a sources=(BLBC/ BLBC.lean Solution.lean)
  local rc=0
  echo "   informational, comments included:"
  grep -rnwE 'sorry|admit|native_decide|implemented_by|unsafe|opaque|extern' \
    "${sources[@]}" > "$TMP/scan.info" || rc=$?
  case "$rc" in
    0) indent < "$TMP/scan.info" || return 1 ;;
    1) echo "   no occurrences" ;;
    *) echo "   could not scan all source files" >&2; return "$rc" ;;
  esac

  rc=0
  grep -rnE '^[[:space:]]*((private|protected|public)[[:space:]]+)?axiom[[:space:]]|skipKernelTC|debug\.skip|set_option[[:space:]]+(debug|trace\.Kernel)' \
    "${sources[@]}" > "$TMP/scan.errors" || rc=$?
  case "$rc" in
    0) indent < "$TMP/scan.errors"
       echo "   axiom declaration or kernel-related option found"
       return 1 ;;
    1) echo "   no axiom declarations or kernel-related options" ;;
    *) echo "   could not check all source files for axioms and kernel options" >&2; return "$rc" ;;
  esac
}

main_axioms() {
  {
    echo "module"
    echo "import BLBC"
    echo "import Solution"
    for t in $STATEMENTS $MAIN_THMS $PALOMAR; do echo "#print axioms $t"; done
  } > "$TMP/Axioms.lean"
  lake env lean "$TMP/Axioms.lean" > "$TMP/axioms.out" 2>&1
  local rc=$?
  indent < "$TMP/axioms.out"
  [ $rc -eq 0 ] || return 1
  # Exactly one line per statement, each with exactly the three standard axioms.
  [ "$(wc -l < "$TMP/axioms.out")" -eq 9 ] || return 1
  for t in $STATEMENTS $MAIN_THMS $PALOMAR; do
    grep -qxF "'$t' $STANDARD" "$TMP/axioms.out" || { echo "   unexpected result for $t"; return 1; }
  done
}

audit() {
  lake env lean --run scripts/AxiomAudit.lean > "$TMP/audit.out" 2>&1
  local rc=$?
  grep -v "^module " "$TMP/audit.out" | indent
  if [ $rc -ne 0 ] || ! grep -q "^PASS " "$TMP/audit.out"; then rc=1; fi
  awk '$1 == "module" {print $2}' "$TMP/audit.out" | LC_ALL=C sort > "$TMP/modules.audit"
  if diff "$TMP/modules.src" "$TMP/modules.audit" > "$TMP/modules.diff"; then
    echo "   $(wc -l < "$TMP/modules.src") BLBC modules matched the source tree"
  else
    echo "   the source tree (<) and the reachable BLBC modules (>) differ:"
    indent < "$TMP/modules.diff"
    rc=1
  fi
  return $rc
}

guards() {
  grep -v '^BLBC$' "$TMP/modules.src" > "$TMP/guard.expected"
  awk '$1 == "import" && $2 == "all" {print $3}' scripts/Guards.lean | LC_ALL=C sort > "$TMP/guard.actual"
  if ! diff -u "$TMP/guard.expected" "$TMP/guard.actual"; then
    echo "   update the proof imports in scripts/Guards.lean"
    return 1
  fi
  lake env lean scripts/Guards.lean > "$TMP/guards.out" 2>&1
  local rc=$?
  indent < "$TMP/guards.out"
  [ $rc -eq 0 ] || return 1
  [ "$(grep -c "^PASS " "$TMP/guards.out")" -eq 4 ] || return 1
}

replay() {
  # Resolve the same pinned module search path once for the independent Lean processes.
  local m LEAN_PATH
  LEAN_PATH="$(lake env printenv LEAN_PATH)" || return 1
  export LEAN_PATH
  : > "$TMP/replay.out"
  while read -r m; do
    if ! lean --run scripts/Replay.lean "$m" < /dev/null > "$TMP/replay.one" 2>&1; then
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
  stage "4. axiom audit and module coverage of the BLBC library" audit
  stage "5. specification guards" guards
  stage "6. kernel replay of the BLBC library" replay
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
