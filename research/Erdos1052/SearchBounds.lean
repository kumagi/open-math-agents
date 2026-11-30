import Mathlib

namespace UnitaryPerfectSearch

/-- Two remaining components can be recovered by factoring u*d. -/
theorem two_component_identity {u d q r : ℤ}
    (h : u*q*r = d*(q+1)*(r+1)) :
    ((u-d)*q-d)*((u-d)*r-d) = u*d := by
  linear_combination (u-d) * h

/-- The divisor on the left of the two-component identity is positive. -/
theorem two_component_positive {u d q r : ℤ} (hd : 0 < d) (hq : 0 ≤ q) (hr : 0 < r)
    (h : u*q*r = d*(q+1)*(r+1)) : 0 < (u-d)*q-d := by
  have he : ((u-d)*q-d)*r = d*(q+1) := by linear_combination h
  have hprod : 0 < ((u-d)*q-d)*r := by rw [he]; positivity
  exact pos_of_mul_pos_left hprod hr.le

private theorem bernoulli_sub (x : ℚ) (hx1 : x ≤ 1) (b : ℕ) :
    1 - (b : ℚ)*x ≤ (1-x)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) b) (sq_nonneg x)]

/-- If b remaining components are all at least q, their abundance
cannot meet u/d unless q is bounded. -/
theorem least_component_upper {u d q : ℚ} {b : ℕ}
    (hu : 0 < u) (hq : 0 < q)
    (h : u*q^b ≤ d*(q+1)^b) :
    (q+1)*(u-d) ≤ (b : ℚ)*u := by
  have hqp : 0 < q+1 := by positivity
  have hfrac : 1 - 1/(q+1) = q/(q+1) := by field_simp; ring
  have hb := bernoulli_sub (1/(q+1))
    (by apply (div_le_iff₀ hqp).mpr; linarith) b
  rw [hfrac, div_pow] at hb
  have hm : q^b/(q+1)^b ≤ d/u := by
    apply (div_le_div_iff₀ (pow_pos hqp b) hu).mpr
    simpa only [mul_comm (q^b) u] using h
  have hc := (le_div_iff₀ hu).mp (hb.trans hm)
  field_simp at hc
  nlinarith only [hc]

end UnitaryPerfectSearch

#print axioms UnitaryPerfectSearch.two_component_identity
#print axioms UnitaryPerfectSearch.least_component_upper
