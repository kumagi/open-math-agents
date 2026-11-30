import LuckyBounded

/-! A finite certificate that covers all subsequent heads once its positive columns become binary. -/

namespace LuckyBounded

open OMA.S_oeis_a000959
open OMA.R_oeis_a000959_R1 (cone_bounds row_nonneg same_rows tail_parity)

/-- With head one and positive columns in {0,2}, all heads inside the finite cone are one. -/
theorem heads_from_binary_tail (t width : ℕ) (ht : 0 < t)
    (hhead : gilbreath (b 2) t 0 = 1)
    (hband : ∀ i, 1 ≤ i → i ≤ width → gilbreath (b 2) t i ≤ 2)
    (d : ℕ) (hd : d ≤ width) :
    gilbreath (b 2) (t+d) 0 = 1 := by
  induction d with
  | zero => simpa using hhead
  | succ d ih =>
    have hb (j : ℕ) (hj : j ≤ width-1) :
        0 ≤ gilbreath (b 2) t (1+j) ∧ gilbreath (b 2) t (1+j) ≤ 2 :=
      ⟨row_nonneg _ _ _ ht, hband _ (by omega) (by omega)⟩
    have hb1 := cone_bounds (b 2) t 1 (width-1) 2 hb d 0 (by omega)
    rw [Nat.add_zero] at hb1
    obtain ⟨nonnegative, atMostTwo⟩ := hb1
    have hp := tail_parity (t+d) 1 (by decide)
    rw [if_neg (by omega : t+d ≠ 0)] at hp
    change |gilbreath (b 2) (t+d) 1 - gilbreath (b 2) (t+d) 0| = 1
    rw [ih (by omega)]
    have binary : gilbreath (b 2) (t+d) 1 = 0 ∨ gilbreath (b 2) (t+d) 1 = 2 := by omega
    rcases binary with h | h <;> norm_num [h]

/-- The same finite certificate checks the alternate modification with first entry four. -/
theorem heads_four_from_binary_tail (t width : ℕ) (ht : 0 < t)
    (hhead : gilbreath (b 2) t 0 = 1)
    (hband : ∀ i, 1 ≤ i → i ≤ width → gilbreath (b 2) t i ≤ 2)
    (d : ℕ) (hd : d ≤ width) :
    gilbreath (b 4) (t+d) 0 = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t+d ≠ 0 by omega)
  have h := heads_from_binary_tail t width ht hhead hband d hd
  rw [hk] at h ⊢
  exact (same_rows k 0).trans h

end LuckyBounded

#print axioms LuckyBounded.heads_from_binary_tail
#print axioms LuckyBounded.heads_four_from_binary_tail
