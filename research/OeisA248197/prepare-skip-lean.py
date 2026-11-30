"""Generate kernel certificates for every excluded block in the fourth-million tail."""

import argparse
from pathlib import Path


N = 3977668
QN = 1346975449


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("reports", nargs="+", type=Path)
    args = parser.parse_args()
    rows = []
    for report in args.reports:
        for line in report.read_text().splitlines():
            kind, *data = line.split()
            if kind != "block":
                continue
            left, right, _, qleft, _, qright, maybe = map(int, data)
            if maybe == 0:
                lhs = (qright+QN)//(left+1+N)
                rhs = (qleft+1+QN+right+N-1)//(right+N)
                assert left < right and qleft < qright and lhs < rhs
                rows.append((left,right,qleft,qright))

    assert len(rows) == 11441
    assert sum(right-left for left, right, *_ in rows) == 11142712636
    out = args.build
    out.mkdir(parents=True, exist_ok=True)
    names = []
    for start in range(0, len(rows), 128):
        name = f"SkipChunk{len(names):02}"
        names.append(name)
        group = rows[start:start+128]
        data = ",\n  ".join("⟨"+", ".join(map(str,row))+"⟩" for row in group)
        span = sum(right-left for left, right, *_ in group)
        content = f"""import SkipBounds

namespace A248197Skip

def {name}.rows : List Block := [
  {data}
]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem {name}.checked :
    {name}.rows.all (excludes {N} {QN}) = true ∧
      ({name}.rows.map (fun b => b.right-b.left)).sum = {span} := by
  decide +kernel

end A248197Skip
"""
        (out/f"{name}.lean").write_text(content)

    imports = "\n".join(f"import {name}" for name in names)
    labels = " ".join(f"{name}.rows" for name in names)
    lists = ", ".join(f"{name}.rows" for name in names)
    alternatives = " | ".join("rfl" for _ in names)
    cases = "\n".join(f"  · exact {name}.checked.1" for name in names)
    result = f"""{imports}

namespace A248197Skip

attribute [local irreducible] {labels}
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def chunks : List (List Block) := [{lists}]

theorem chunk_checked {{chunk : List Block}} (h : chunk ∈ chunks) :
    chunk.all (excludes {N} {QN}) = true := by
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {alternatives}
{cases}

theorem skipped_block_sound {{Q : ℕ → ℕ}} (hQ : StrictMono Q)
    (hN : Q {N} = {QN}) {{b : Block}} (hb : b ∈ chunks.flatten)
    (hl : Q b.left = b.qLeft) (hr : Q b.right = b.qRight)
    (m : ℕ) (hmL : b.left < m) (hmR : m ≤ b.right) :
    ¬ (m+{N}) ∣ (Q m+Q {N}) := by
  obtain ⟨chunk, hch, hmem⟩ := List.mem_flatten.mp hb
  have hcert := List.all_eq_true.mp (chunk_checked hch) b hmem
  rw [← hN] at hcert
  exact sound hQ hl hr hcert m hmL hmR

end A248197Skip

#print axioms A248197Skip.chunk_checked
#print axioms A248197Skip.skipped_block_sound
"""
    (out/"SkipResult.lean").write_text(result)
    print(f"{len(rows)} blocks in {len(names)} independently checked chunks")


if __name__ == "__main__":
    main()
