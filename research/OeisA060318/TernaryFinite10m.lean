import TernaryBounded

/-! A finite certificate for all exponents through 10,000,000. -/

namespace A060318

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked10m : certifiedFast 10000000 65 15 = true := by decide +kernel

theorem omission_iff_10m (n : ℕ) (hn : n ≤ 10000000) :
    2 ∉ Nat.digits 3 (2^n-1) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 8 := by
  constructor
  · intro hm
    have h := certifiedFast_sound 10000000 65 15 n (by decide) (by decide) (by decide)
      checked10m hn hm
    simpa [known, List.contains_eq_mem, or_assoc] using h
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

end A060318

#print axioms A060318.omission_iff_10m
