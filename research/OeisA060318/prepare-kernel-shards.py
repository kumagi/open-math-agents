"""Generate separate Lean checks and their exact bounded omission theorem."""
import argparse
from pathlib import Path


def generate(out, bound, width, peel, block):
    depth = 0
    period = 2
    while period <= bound:
        period *= 3
        depth += 1
    if width <= max(depth, 1) or not 0 <= peel <= depth or block < 1:
        raise ValueError("require width > max(depth, 1), 0 <= peel <= depth, block >= 1")
    remaining = depth - peel
    shards = ((1 << (peel + 1)) + block - 1) // block
    out.mkdir(parents=True, exist_ok=True)
    names = []
    for shard in range(shards):
        name = f"TernaryChunk{shard:02}"
        names.append(name)
        (out / f"{name}.lean").write_text(f"""import TernaryShards

namespace A060318

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem {name}.checked : shardCheck {bound} {width} {peel} {remaining} {block} {shard} = true := by
  decide +kernel

end A060318
""")

    imports = "\n".join(f"import {name}" for name in names)
    choices = "\n".join(f"  · exact {name}.checked" for name in names)
    (out / "TernaryFiniteSharded.lean").write_text(f"""{imports}

namespace A060318

set_option maxHeartbeats 0 in
private theorem checks (j : ℕ) (hj : j < {shards}) :
    shardCheck {bound} {width} {peel} {remaining} {block} j = true := by
  interval_cases j
{choices}

private theorem checked : certifiedFast {bound} {width} {depth} = true := by
  exact certifiedFast_of_shards {bound} {width} {peel} {remaining} {block} {shards}
    (by decide) (by decide +kernel) checks

/-- The five omissions are the only exceptions through {bound:,}. -/
theorem omission_iff_sharded (n : ℕ) (hn : n ≤ {bound}) :
    2 ∉ Nat.digits 3 (2^n-1) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 8 := by
  constructor
  · intro hm
    have h := certifiedFast_sound {bound} {width} {depth} n (by decide) (by decide) (by decide)
      checked hn hm
    simpa [known, List.contains_eq_mem, or_assoc] using h
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

end A060318

#print axioms A060318.omission_iff_sharded
""")
    print(f"{bound:,}, period {period:,}, {shards} independent kernel checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("bound", type=int)
    parser.add_argument("width", type=int)
    parser.add_argument("peel", type=int)
    parser.add_argument("block", type=int)
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("bound must be at least 2")
    generate(args.output, args.bound, args.width, args.peel, args.block)
