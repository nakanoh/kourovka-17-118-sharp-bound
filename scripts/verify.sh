#!/usr/bin/env bash
# Run from a checkout with the pinned Lean toolchain and Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
lake_cmd=(lake)
# Optional local cache mirror. Normal GitHub and Palomar builds use the manifest.
if [[ -n ${LEAN_LOCAL_OVERRIDES:-} ]]; then
  lake_cmd+=("--packages=$LEAN_LOCAL_OVERRIDES")
fi
case "${1:-all}" in
  all|build|replay) ;;
  *) echo "Usage: bash scripts/verify.sh [build|replay]" >&2; exit 2 ;;
esac
if [[ ${1:-all} != replay ]]; then
python3 scripts/challenge.py --check
python3 - <<'PY'
from pathlib import Path
import json, re
paths = sorted(Path(".").glob("*.lean")) + sorted(Path("Kourovka17118").glob("*.lean"))
assert len(paths) == 7
for path in paths:
    text = path.read_text(encoding="utf-8")
    if path.name == "Challenge.lean":
        if text.count("  sorry\n") != 4:
            raise SystemExit("Expected exactly four statement placeholders")
        text = text.replace("  sorry\n", "")
    if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe)\b", text):
        raise SystemExit("Disallowed token in " + str(path))
print("Lean source scan passed for", len(paths), "files.")
print("Lean lines including the statement-only Challenge and Audit:",
      sum(len(p.read_text(encoding="utf-8").splitlines()) for p in paths))
print("Mathlib revision:", next(p["rev"] for p in json.load(open("lake-manifest.json"))
                                ["packages"] if p["name"] == "mathlib"))
PY
lean --version | grep -F 'version 4.36.0,'
"${lake_cmd[@]}" --wfail build
fi
if [[ ${1:-all} == build ]]; then exit 0; fi
# Each invocation replays just one module using its checked imports.
for m in Kourovka17118.Cube Kourovka17118.Upper Kourovka17118.Unitriangular \
         Kourovka17118.Rotation Solution Challenge; do
  "${lake_cmd[@]}" env leanchecker -v "$m"
done
audit=$(mktemp -d)
trap 'rm -rf "$audit"' EXIT
"${lake_cmd[@]}" env lean -DwarningAsError=true Audit.lean | tee "$audit/axioms.txt"
python3 - "$audit/axioms.txt" <<'PY'
from pathlib import Path
import json, re, sys
required = set(json.load(open("comparator.json"))["theorem_names"])
checks = set(re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M))
records = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$",
                          Path(sys.argv[1]).read_text(), re.M))
if not required <= checks or records.keys() != checks:
    raise SystemExit("Missing axiom audit results")
for decl, axioms in records.items():
    if set(axioms.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms for " + decl)
print("Axiom audit passed for", len(checks), "declarations.")
PY
