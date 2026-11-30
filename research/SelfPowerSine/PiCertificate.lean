import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! Exact interval certificates for the nested-square-root bounds on π. -/

namespace SelfPowerSine

open Real

abbrev Interval := ℕ × ℕ

def intervalOK (scale : ℕ) (previous next : Interval) : Bool :=
  decide (next.1^2 ≤ (2*scale+previous.1)*scale ∧
    (2*scale+previous.2)*scale ≤ next.2^2)

def chainOK (scale : ℕ) (first : Interval) : List Interval → Bool
  | [] => true
  | next :: rest => intervalOK scale first next && chainOK scale next rest

def finalInterval (first : Interval) : List Interval → Interval
  | [] => first
  | next :: rest => finalInterval next rest

def Encloses (scale : ℕ) (b : Interval) (x : ℝ) : Prop :=
  (b.1 : ℝ)/scale ≤ x ∧ x ≤ (b.2 : ℝ)/scale

private theorem interval_step {scale : ℕ} (hs : 0 < scale) {b c : Interval} {x : ℝ}
    (hx : Encloses scale b x) (h : intervalOK scale b c = true) :
    Encloses scale c (Real.sqrt (2+x)) := by
  obtain ⟨hlo,hhi⟩ := of_decide_eq_true h
  have hsr : (0:ℝ) < scale := by exact_mod_cast hs
  have hpow : (0:ℝ) < (scale:ℝ)^2 := by positivity
  constructor
  · apply Real.le_sqrt_of_sq_le
    calc
      ((c.1:ℝ)/scale)^2 ≤ 2+(b.1:ℝ)/scale := by
        rw [div_pow, div_le_iff₀ hpow]
        have he : (2+(b.1:ℝ)/scale)*(scale:ℝ)^2 = (2*(scale:ℝ)+b.1)*scale := by
          field_simp
        rw [he]
        exact_mod_cast hlo
      _ ≤ 2+x := add_le_add_right hx.1 _
  · apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      2+x ≤ 2+(b.2:ℝ)/scale := add_le_add_right hx.2 _
      _ ≤ ((c.2:ℝ)/scale)^2 := by
        rw [div_pow, le_div_iff₀ hpow]
        have he : (2+(b.2:ℝ)/scale)*(scale:ℝ)^2 = (2*(scale:ℝ)+b.2)*scale := by
          field_simp
        rw [he]
        exact_mod_cast hhi

theorem chain_sound {scale : ℕ} (hs : 0 < scale) (b : Interval) (steps : List Interval)
    {x : ℝ} (hx : Encloses scale b x) (h : chainOK scale b steps = true) :
    Encloses scale (finalInterval b steps) (sqrtTwoAddSeries x steps.length) := by
  induction steps generalizing b x with
  | nil => exact hx
  | cons c steps ih =>
    obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, sqrtTwoAddSeries_succ]
    exact ih c (interval_step hs hx hb) hc

theorem pi_bounds_of_chain {k scale lo hi : ℕ} {a b : ℝ}
    (h : Encloses scale (lo,hi) (sqrtTwoAddSeries 0 k))
    (ha : (hi:ℝ)/scale ≤ 2 - (a / (2:ℝ)^(k+1))^2)
    (hb : 2 - ((b - 1/(4:ℝ)^k)/(2:ℝ)^(k+1))^2 ≤ (lo:ℝ)/scale)
    (hb' : 1/(4:ℝ)^k ≤ b) : a < π ∧ π < b := by
  exact ⟨pi_lower_bound_start k (by simpa using h.2.trans ha),
    pi_upper_bound_start k (by simpa using hb.trans h.1) hb'⟩

theorem digit_of_pi_bounds {n z : ℕ} {lo hi : ℝ} (hl : lo < π) (hu : π < hi)
    (h₁ : (z:ℝ)*(2*hi) ≤ (n:ℝ)^(n+1))
    (h₂ : (n:ℝ)^(n+1) < (z+1:ℝ)*(2*lo)) :
    ⌊(n:ℝ)^(n+1)/(2*π)⌋ % (n:ℤ) = (z:ℤ) % (n:ℤ) := by
  congr 1
  apply Int.floor_eq_iff.mpr
  have hpos : (0:ℝ) < 2*π := by positivity
  constructor
  · rw [le_div_iff₀ hpos]
    push_cast
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h₁
  · rw [div_lt_iff₀ hpos]
    push_cast
    exact h₂.trans (mul_lt_mul_of_pos_left (by linarith) (by positivity))

end SelfPowerSine

#print axioms SelfPowerSine.chain_sound
#print axioms SelfPowerSine.digit_of_pi_bounds
