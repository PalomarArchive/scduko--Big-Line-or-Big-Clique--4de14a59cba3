#!/usr/bin/env bash
# Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
# SPDX-License-Identifier: Apache-2.0

# Run from a Linux checkout with the Mathlib cache and working bubblewrap.
set -euo pipefail
cd "$(dirname "$0")/.."
for command_name in lean lake python3 bwrap; do
  command -v "$command_name" >/dev/null || { echo "Missing $command_name" >&2; exit 1; }
done

# Keep the project configuration free of checker commands. Use an ephemeral
# copy to enable the two external kernels provided with this Lean release.
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
from pathlib import Path
import sys

config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
if "external_kernels" in config:
    raise SystemExit("Remove external_kernels from the submitted configuration")
config.pop("enable_nanoda", None)
tools = Path(sys.argv[2]) / "bin"
config["external_kernels"] = {
    "nanoda": [str(tools / "nanoda_bin")],
    "con-ron": [str(tools / "con-ron")],
}
Path(sys.argv[1]).write_text(json.dumps(config) + "\n", encoding="utf-8")
PY
lake comparator --config "$config"
