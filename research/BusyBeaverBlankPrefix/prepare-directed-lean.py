"""Generate finite Lean modules from the independent per-row counts."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import runpy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    out = args.directory
    out.mkdir(parents=True, exist_ok=True)
    classify = runpy.run_path(str(Path(__file__).with_name("check-five-counts.py")))["classify"]
    proof_names = []
    expected = []
    for first in range(25):
        counts = Counter(classify((6, first, *tail)) for tail in product(range(25), repeat=3))
        row = tuple(counts["mark", elapsed, True] for elapsed in range(1, 5))
        name = f"DirectedBlock{first:02}"
        proof_names.append(name)
        expected.append(row)
        (out / f"{name}.lean").write_text(f"""import DirectedFinite

/-! The kernel count at the first free zero-read instruction {first}. -/

namespace BlankPrefix

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem {name}.checked : directedBlock {first} = {row} := by decide +kernel

end BlankPrefix
""")
    imports = "\n".join(f"import {name}" for name in proof_names)
    proofs = "\n".join(f"  · exact {name}.checked" for name in proof_names)
    table = ",\n  ".join(map(str, expected))
    total = tuple(sum(row[i] for row in expected) for i in range(4))
    (out / "DirectedAggregate.lean").write_text(f"""{imports}

/-! Combine the independently checked counts for the 25 first free rows. -/

namespace BlankPrefix

private def recorded : Fin 25 → DirectedTally := fun i => #[
  {table}][i.val]!

private theorem blocks_checked (i : Fin 25) : directedBlock i = recorded i := by
  fin_cases i
{proofs}

set_option maxHeartbeats 0 in
theorem checked_directed_total : directedTotal = {total} := by
  unfold directedTotal
  simp_rw [blocks_checked]
  decide +kernel

end BlankPrefix

#print axioms BlankPrefix.checked_directed_total
""")
    print("25 independent rows, total", total)


if __name__ == "__main__":
    main()
