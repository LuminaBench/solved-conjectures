#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
project="${1:-${LEAN_PROJECT:-${LAB_DIR:-$HOME/Downloads/lean-lab}/formal-conjectures}}"
if [[ $# -gt 1 || ! -d "$project" ]]; then
  echo "Usage: bash scripts/verify_all.sh /path/to/pinned-lean-project" >&2
  exit 2
fi
project="$(cd "$project" && pwd)"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/solved-conjectures.XXXXXXXX")"
trap 'rm -rf "$scratch"' EXIT
export PYTHONDONTWRITEBYTECODE=1
shopt -s nullglob
entries=("$root"/solves/*/meta.json)
if (( ${#entries[@]} == 0 )); then echo "No solve entries found." >&2; exit 1; fi
for metadata in "${entries[@]}"; do
  entry="$(dirname "$metadata")"
  echo "Checking $(basename "$entry")"
  (cd "$project" && lake env lean -DwarningAsError=true "$entry/Proof.lean") 2>&1 | tee "$scratch/lean.log"
  python3 -B -c '
import json
from pathlib import Path
import re
import sys

meta = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
log = Path(sys.argv[2]).read_text(encoding="utf-8")
permitted = {"propext", "Classical.choice", "Quot.sound"}
reports = {}
for name, deps in re.findall(r"\x27([^\x27]+)\x27 depends on axioms:\s*\[([^\]]*)\]", log):
    reports[name] = {item.strip() for item in deps.split(",") if item.strip()}
for name in re.findall(r"\x27([^\x27]+)\x27 does not depend on any axioms", log):
    reports[name] = set()
for name, deps in reports.items():
    if deps - permitted:
        raise SystemExit(f"{name}: unexpected axioms {sorted(deps - permitted)}")
main = meta["main_theorem_name"]
if main not in reports or reports[main] != set(meta["axioms"]):
    raise SystemExit(f"{main}: current axiom output does not match meta.json")
if re.search(r"(?:^|\s)warning:", log, re.MULTILINE | re.IGNORECASE):
    raise SystemExit("Lean reported a warning")
' "$metadata" "$scratch/lean.log"
  (cd "$entry" && python3 -B verify.py)
done
echo "All proofs, axiom reports and Python checks passed."
