#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 0.10 Check the twelve published propositions and their Lean axiom lists.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1-} == --test ]]; then
  test -s RegistryChallenge.lean
  test -s RegistrySolution.lean
  test -s comparator.json
  test "$(grep -c '^#print axioms ' PrintAxioms.lean)" = 12
  exit 0
fi
lake build RegistrySolution
probe=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$probe"
python3 - "$probe" <<'PY'
import json
import re
import sys
from pathlib import Path

def main():
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    names = json.loads(Path("comparator.json").read_text())["theorem_names"]
    results = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", sys.argv[1]))
    if len(names) != 12 or set(results) != set(names):
        raise SystemExit("Incomplete axiom report")
    for name, report in results.items():
        found = {entry.strip() for entry in report.split(",") if entry.strip()}
        if found - allowed:
            raise SystemExit(f"Unexpected axioms in {name}: {found - allowed}")

if __name__ == "__main__":
    main()
PY
lake --no-cache comparator --config=comparator.json
