#!/usr/bin/env bash
# Run after scripts/verify.sh. Each stage can also run on its own.
set -euo pipefail
cd "$(dirname "$0")/.."
stage=${1:-all}
case "$stage" in
  all|comparator|nanoda|con-ron) ;;
  *) echo "Usage: bash scripts/compare.sh [comparator|nanoda|con-ron]" >&2; exit 2 ;;
esac

bin="$(lean --print-prefix)/bin"
targets=(Kourovka17118.kourovka_17_118_{upper,extremal,lower,optimal})
axioms=(propext Quot.sound Classical.choice)
python3 - "${targets[@]}" "${axioms[@]}" <<'PY'
import json, sys
from pathlib import Path
if json.loads(Path("comparator.json").read_text()) != {
    "challenge_module": "Challenge", "solution_module": "Solution",
    "theorem_names": sys.argv[1:5], "permitted_axioms": sys.argv[5:]
}:
    raise SystemExit("Unexpected comparator configuration")
PY

if [[ $stage == all || $stage == comparator ]]; then
  # Lake builds and exports both modules in its own bubblewrap sandbox.
  "$bin/lake" comparator
  if [[ $stage == comparator ]]; then exit 0; fi
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake_cmd=("$bin/lake")
if [[ -n ${LEAN_LOCAL_OVERRIDES:-} ]]; then
  lake_cmd+=("--packages=$LEAN_LOCAL_OVERRIDES")
fi
# Match Lake 4.36.0's builtinTargets and primitiveTargets. Never reuse a cached export.
ndjson="$work/Solution.ndjson"
"${lake_cmd[@]}" env "$bin/leanexport" Solution -- \
  Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" "${axioms[@]}" \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > "$ndjson"
test -s "$ndjson"
sha256sum "$ndjson"

if [[ $stage == all || $stage == nanoda ]]; then
  python3 - "$ndjson" "${axioms[@]}" > "$work/nanoda.json" <<'PY'
import json, sys
json.dump({
    "use_stdin": False, "export_file_path": sys.argv[1],
    "permitted_axioms": sys.argv[2:], "unpermitted_axiom_hard_error": True,
    "num_threads": 2, "nat_extension": True, "string_extension": True
}, sys.stdout)
PY
  "$bin/nanoda_bin" "$work/nanoda.json"
  echo "NanoDa accepted the Solution export."
fi
if [[ $stage == all || $stage == con-ron ]]; then
  "$bin/con-ron" --verified --jobs=2 "$ndjson"
  echo "con-ron accepted the Solution export."
fi
