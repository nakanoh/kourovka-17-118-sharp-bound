"""Extract just the four Palomar statements from Solution.lean."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
solution = (root / "Solution.lean").read_text(encoding="utf-8")
config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
header = solution[:solution.index("public import")]
header += """public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup

/-!
# Kourovka 17.118 under a nilpotency class bound

The zeroth lower central term is the whole group. Vanishing of term c means
class at most c. The p-th power identity allows the trivial subgroup.
These four statements are the comparison targets. The proofs are in Solution.
-/

public section

namespace Kourovka17118

"""
targets = []
statements = []
for block in solution.split("\n/-- ")[1:]:
    statement, delimiter, proof = block.partition(" := by\n")
    match = re.search(r"^theorem (\w+) :", statement, re.M)
    if not match or not delimiter or not proof.strip():
        raise SystemExit("Unexpected theorem format in Solution.lean")
    targets.append("Kourovka17118." + match.group(1))
    statements.append("/-- " + statement + " := by\n  sorry\n")
if targets != config["theorem_names"] or len(targets) != 4:
    raise SystemExit("Unexpected comparison targets")
text = header + "\n".join(statements) + "\nend Kourovka17118\n"
if len(text.splitlines()) > 300 or len(text.encode("utf-8")) > 32 * 1024:
    raise SystemExit("Challenge exceeds the review size limit")
path = root / "Challenge.lean"
if sys.argv[1:] == ["--check"]:
    if path.read_text(encoding="utf-8") != text:
        raise SystemExit("Regenerate the four statements with python3 scripts/challenge.py")
else:
    path.write_text(text, encoding="utf-8")
