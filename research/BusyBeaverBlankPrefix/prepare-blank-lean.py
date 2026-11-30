"""Generate Lean count certificates from the independent 25-step simulation."""

import argparse
from itertools import product
from pathlib import Path
import runpy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    out = args.directory
    out.mkdir(parents=True, exist_ok=True)
    survives = runpy.run_path(str(Path(__file__).with_name("check-blank-horizon.py")))["survives"]
    names = []
    counts = []
    for first in range(25):
        count = sum(survives((6, first, *tail)) for tail in product(range(25), repeat=3))
        name = f"BlankBlock{first:02}"
        names.append(name)
        counts.append(count)
        (out / f"{name}.lean").write_text(f"""import BlankFinite

namespace BlankPrefix

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem {name}.checked : blankBlock {first} = {count} := by decide +kernel

end BlankPrefix
""")
    imports = "\n".join(f"import {name}" for name in names)
    proofs = "\n".join(f"  · exact {name}.checked" for name in names)
    (out / "BlankAggregate.lean").write_text(f"""{imports}

namespace BlankPrefix

private def recorded : Fin 25 → ℕ := fun i => #{counts}[i.val]!

private theorem blocks_checked (i : Fin 25) : blankBlock i = recorded i := by
  fin_cases i
{proofs}

set_option maxHeartbeats 0 in
theorem checked_blank_total : blankTotal = {sum(counts)} := by
  unfold blankTotal
  simp_rw [blocks_checked]
  decide +kernel

end BlankPrefix

#print axioms BlankPrefix.checked_blank_total
""")
    print("25 independent rows, total", sum(counts))


if __name__ == "__main__":
    main()
