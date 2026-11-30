"""Build separate kernel checks for the closest case in every scan shard."""

import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    records = [line.split() for line in args.report.read_text().splitlines()]
    pairs = [tuple(map(int, row[1:3])) for row in records if row[0] == "closest"]
    assert pairs and len(pairs) == sum(row[0] == "complete" for row in records)
    assert len({m for m, _ in pairs}) == len(pairs)
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    names = []
    (out/"CloseRow.lean").write_text("""import CloseBounded
import CloseFastLog

namespace TwoBasesClose

def rowOK (p : ℕ × ℕ) : Bool :=
  checkRowWith (fastLower closeGrid) (fastUpper closeGrid) p.1 p.2 &&
    decide (p.1 ≠ 2^p.1.log2)

theorem close_row_excluded {x : ℝ} {m label : ℕ}
    (hm : (2 : ℝ)^x = m) (h : rowOK (m,label) = true) :
    ¬ ∃ n : ℕ, (3 : ℝ)^x = n := by
  rintro ⟨n, hn⟩
  change (checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label &&
    decide (m ≠ 2^m.log2)) = true at h
  have hrow : checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label = true := by
    cases hv : checkRowWith (fastLower closeGrid) (fastUpper closeGrid) m label
    · simp [hv] at h
    · rfl
  rw [hrow, Bool.true_and] at h
  have hnop := of_decide_eq_true h
  obtain ⟨j, rfl⟩ := row_sound_with (fun _ h => close_fast_bounds h) hm hn hrow
  rw [Real.rpow_natCast] at hm
  have he : m = (2 : ℕ)^j := by exact_mod_cast hm.symm
  have hlog : m.log2 = j := by rw [he, Nat.log2_two_pow]
  exact hnop (by simpa only [hlog] using he)

end TwoBasesClose
""")
    for first in range(0, len(pairs), 48):
        name = f"CloseFastRows{len(names):02}"
        names.append(name)
        rows = ",\n  ".join(str(pair) for pair in pairs[first:first+48])
        (out/f"{name}.lean").write_text(f"""import CloseRow

namespace TwoBasesClose

def {name}.rows : List (ℕ × ℕ) := [
  {rows}
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {name}.checked : {name}.rows.all rowOK = true := by
  decide +kernel

end TwoBasesClose
""")
    joined = ", ".join(f"{name}.rows" for name in names)
    abstract = " ".join(f"{name}.rows" for name in names)
    alternatives = " | ".join(["rfl"] * len(names))
    checks = " | ".join(f"exact {name}.checked" for name in names)
    result = "\n".join(f"import {name}" for name in names)
    result += f"""

namespace TwoBasesClose

attribute [local irreducible] {abstract}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def closestChunks : List (List (ℕ × ℕ)) := [{joined}]

theorem closest_chunk_checked {{chunk : List (ℕ × ℕ)}} (h : chunk ∈ closestChunks) :
    chunk.all rowOK = true := by
  simp only [closestChunks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {alternatives} <;> first | {checks}

def closestRows : List (ℕ × ℕ) := closestChunks.flatten

theorem closest_cases_excluded {{x : ℝ}} {{m label : ℕ}} (hm : (2 : ℝ)^x = m)
    (h : (m, label) ∈ closestRows) : ¬ ∃ n : ℕ, (3 : ℝ)^x = n := by
  obtain ⟨chunk, hchunk, hrow⟩ := List.mem_flatten.mp h
  exact close_row_excluded hm (List.all_eq_true.mp (closest_chunk_checked hchunk) _ hrow)

end TwoBasesClose

#print axioms TwoBasesClose.closest_chunk_checked
#print axioms TwoBasesClose.closest_cases_excluded
"""
    (out/"CloseFastResult.lean").write_text(result)
    print(f"{len(pairs)} closest cases in {len(names)} chunks")


if __name__ == "__main__":
    main()
