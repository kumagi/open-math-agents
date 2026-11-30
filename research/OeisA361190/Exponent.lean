import Mathlib

namespace A361190

open Real

/-- The wedge angle is not a rational multiple of π. -/
theorem angle_div_pi_irrational : Irrational (arctan (sqrt 2) / π) := by
  intro h
  obtain ⟨q, hq⟩ := h
  change (q : ℝ) = arctan (sqrt 2) / π at hq
  have hang : 2 * arctan (sqrt 2) = ((2 * q : ℚ) : ℝ) * π := by
    push_cast
    rw [hq]
    field_simp
  have hs : sqrt (2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hcos : cos (2 * arctan (sqrt 2)) = -(1/3 : ℝ) := by
    rw [cos_two_mul, cos_arctan, hs, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have forbidden := niven ⟨2 * q, hang⟩ ⟨-1/3, by rw [hcos]; norm_num⟩
  rw [hcos] at forbidden
  norm_num at forbidden

/-- The conjectured polynomial-decay exponent for A361190 is irrational. -/
theorem exponent_irrational : Irrational (1 + π / arctan (sqrt 2)) := by
  have h := angle_div_pi_irrational.inv
  have he : (arctan (sqrt 2) / π)⁻¹ = π / arctan (sqrt 2) := inv_div _ _
  rw [he] at h
  simpa only [Rat.cast_one] using h.ratCast_add 1

end A361190

#print axioms A361190.exponent_irrational
