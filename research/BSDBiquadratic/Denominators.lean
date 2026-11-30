import Mathlib

/-! The 2-adic denominator of a point on the Mordell curve grows under doubling. -/

namespace BSDBiquadratic

local notation "ν" => padicNorm 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def doubleAbscissa (q : ℚ) : ℚ :=
  (q^4+16*q)/(4*(q^3-2))

private theorem norm_pow (q : ℚ) (k : ℕ) : ν (q^k) = (ν q)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem norm_two : ν 2 = 1/2 := by
  simpa using (padicNorm.padicNorm_p_of_prime (p := 2))

theorem norm_four : ν 4 = 1/4 := by
  rw [show (4:ℚ) = 2^2 by norm_num, norm_pow, norm_two]
  norm_num

private theorem norm_sixteen : ν 16 = 1/16 := by
  rw [show (16:ℚ) = 2^4 by norm_num, norm_pow, norm_two]
  norm_num

private theorem dominant_add {q r : ℚ} (h : ν r < ν q) : ν (q+r) = ν q :=
  (padicNorm.add_eq_max_of_ne (ne_of_gt h)).trans (max_eq_left h.le)

theorem norm_cubic (q : ℚ) (h : 1 < ν q) : ν (q^3-2) = (ν q)^3 := by
  rw [sub_eq_add_neg, dominant_add, norm_pow]
  rw [padicNorm.neg, norm_two, norm_pow]
  exact (by norm_num : (1/2:ℚ) < 1).trans (one_lt_pow₀ h (by decide))

theorem norm_double (q : ℚ) (h : 1 < ν q) : ν (doubleAbscissa q) = 4*ν q := by
  have ht : ν (16*q) < ν (q^4) := by
    rw [padicNorm.mul, norm_sixteen, norm_pow]
    have h3 : 1 < (ν q)^3 := one_lt_pow₀ h (by decide)
    have hm := mul_lt_mul_of_pos_right ((by norm_num : (1/16:ℚ) < 1).trans h3) (by linarith)
    simpa [pow_succ', mul_comm] using hm
  rw [doubleAbscissa, padicNorm.div, dominant_add ht, norm_pow, padicNorm.mul, norm_four,
    norm_cubic q h]
  have hn : ν q ≠ 0 := by linarith
  field_simp

theorem cubic_ne_zero (q : ℚ) (h : 1 < ν q) : q^3-2 ≠ 0 := by
  intro hz
  have he := norm_cubic q h
  rw [hz, padicNorm.zero] at he
  exact (ne_of_gt (pow_pos (by linarith : 0 < ν q) 3)) he.symm

theorem norm_odd_div_four (z : ℤ) (hz : ¬(2:ℤ) ∣ z) : ν ((z:ℚ)/4) = 4 := by
  rw [padicNorm.div, (padicNorm.int_eq_one_iff (p := 2) z).mpr hz, norm_four]
  norm_num

end BSDBiquadratic

#print axioms BSDBiquadratic.norm_double
