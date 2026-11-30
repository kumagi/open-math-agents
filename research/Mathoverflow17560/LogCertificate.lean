import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Integer certificates for the logarithms in the two-base exponent problem. -/

namespace TwoBases

set_option maxHeartbeats 0

open Finset

def scale : ℕ := 18446744073709551616

def term (u v i : ℕ) : ℕ :=
  let e := 2*i+1
  (scale*(u-v)^e)/((u+v)^e*e)

/-- Twice the scaled, rounded-down, 24-term odd logarithm series. -/
def smallScore (u v : ℕ) : ℕ := 2 * ∑ i ∈ range 24, term u v i

theorem term_bounds {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) (i : ℕ) :
    let r := ((u : ℝ)-v)/(u+v)
    (term u v i : ℝ) ≤ (scale : ℝ)*r^(2*i+1)/(2*i+1) ∧
      (scale : ℝ)*r^(2*i+1)/(2*i+1) ≤ (term u v i : ℝ)+1 := by
  dsimp only
  let e := 2*i+1
  let A := scale*(u-v)^e
  let D := (u+v)^e*e
  have hD : 0 < D := by
    dsimp [D, e]
    positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have cast_term : (scale : ℝ)*(((u : ℝ)-v)/(u+v))^(2*i+1)/(2*i+1) =
      (A : ℝ)/(D : ℝ) := by
    have he : (e : ℝ) = 2*(i : ℝ)+1 := by simp [e]
    rw [← he]
    change (scale : ℝ)*(((u : ℝ)-v)/(u+v))^e/(e : ℝ) = (A : ℝ)/(D : ℝ)
    simp only [A, D, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hvu]
    rw [div_pow, ← mul_div_assoc, div_div]
  rw [cast_term]
  change ((A/D : ℕ) : ℝ) ≤ (A : ℝ)/D ∧ (A : ℝ)/D ≤ ((A/D : ℕ) : ℝ)+1
  constructor
  · apply (le_div_iff₀ hDR).mpr
    exact_mod_cast Nat.div_mul_le_self A D
  · apply (div_le_iff₀ hDR).mpr
    have hh := Nat.lt_mul_div_succ A hD
    rw [Nat.mul_comm] at hh
    exact_mod_cast hh.le

theorem small_bounds {u v : ℕ} (hv : 0 < v) (hvu : v ≤ u) (huv : u ≤ 2*v) :
    (smallScore u v : ℝ) ≤ (scale : ℝ)*Real.log ((u : ℝ)/v) ∧
    (scale : ℝ)*Real.log ((u : ℝ)/v) ≤ (smallScore u v : ℝ)+49 := by
  let r : ℝ := ((u : ℝ)-v)/(u+v)
  let F : ℝ := ∑ i ∈ range 24, r^(2*i+1)/(2*i+1)
  let lo : ℝ := ∑ i ∈ range 24, (term u v i : ℝ)
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have huvR : (u : ℝ) ≤ 2*v := by exact_mod_cast huv
  have hvuR : (v : ℝ) ≤ u := by exact_mod_cast hvu
  have hden : (0 : ℝ) < (u : ℝ)+v := by positivity
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hvuR) hden.le
  have hr3 : r ≤ 1/3 := (div_le_iff₀ hden).mpr (by linarith)
  have hr1 : r < 1 := hr3.trans_lt (by norm_num)
  have hrat : (1+r)/(1-r) = (u : ℝ)/v := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hr1.ne') hvr.ne').mpr
    dsimp [r]
    field_simp [hden.ne']
    ring
  have hsc : (0 : ℝ) ≤ scale := Nat.cast_nonneg _
  have hbelow : lo ≤ (scale : ℝ)*F := by
    dsimp [lo,F]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_div_assoc]
    exact (term_bounds hv hvu i).1
  have habove : (scale : ℝ)*F ≤ lo+24 := by
    calc
      _ = ∑ i ∈ range 24, (scale : ℝ)*(r^(2*i+1)/(2*i+1)) := by dsimp only [F]; rw [mul_sum]
      _ ≤ ∑ i ∈ range 24, ((term u v i : ℝ)+1) := by
        apply sum_le_sum
        intro i _
        rw [← mul_div_assoc]
        exact (term_bounds hv hvu i).2
      _ = _ := by simp [lo, sum_add_distrib]
  have hp2 := pow_le_pow_left₀ hr0 hr3 2
  have hp49 := pow_le_pow_left₀ hr0 hr3 49
  have hD : 0 < 1-r^2 := by nlinarith
  have htail : (scale : ℝ)*(r^49/(1-r^2)) ≤ 1/2 := by
    calc
      _ ≤ (scale : ℝ)*((1/3 : ℝ)^49/(1-(1/3 : ℝ)^2)) := by
        apply mul_le_mul_of_nonneg_left _ hsc
        exact (div_le_div_of_nonneg_right hp49 hD.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
      _ ≤ _ := by norm_num [scale]
  have h1 := Real.sum_range_le_log_div hr0 hr1 24
  have h2 := Real.log_div_le_sum_range_add hr0 hr1 24
  rw [hrat] at h1 h2
  change F ≤ (1/2)*Real.log ((u : ℝ)/v) at h1
  change (1/2)*Real.log ((u : ℝ)/v) ≤ F+r^49/(1-r^2) at h2
  have hs : (smallScore u v : ℝ) = 2*lo := by simp only [smallScore, lo, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  rw [hs]
  have hb : (scale : ℝ)*F ≤ (1/2)*((scale : ℝ)*Real.log ((u : ℝ)/v)) := by
    rw [← mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 hsc
  have ha : (1/2)*((scale : ℝ)*Real.log ((u : ℝ)/v)) ≤
      (scale : ℝ)*F+(scale : ℝ)*(r^49/(1-r^2)) := by
    rw [mul_left_comm (1/2 : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left h2 hsc
  exact ⟨by linarith [hbelow.trans hb], by linarith [ha, habove, htail]⟩

def lower (u : ℕ) : ℕ := u.log2 * smallScore 2 1 + smallScore u (2^u.log2)

def upper (u : ℕ) : ℕ := lower u+49*(u.log2+1)

theorem log_bounds {u : ℕ} (hu : 0 < u) :
    (lower u : ℝ) ≤ (scale : ℝ)*Real.log u ∧
    (scale : ℝ)*Real.log u ≤ (upper u : ℝ) := by
  let k := u.log2
  let v : ℕ := 2^k
  have hv : 0 < v := by dsimp [v]; positivity
  have hvu : v ≤ u := Nat.log2_self_le hu.ne'
  have huv : u ≤ 2*v := by
    have h := Nat.lt_log2_self (n := u)
    rw [pow_succ, mul_comm] at h
    exact h.le
  have hnorm := small_bounds hv hvu huv
  have hTwo := small_bounds (u := 2) (v := 1) (by decide) (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, div_one] at hTwo
  have hm : Real.log ((u : ℝ)/v) + (k : ℝ)*Real.log 2 = Real.log u := by
    have hvr : (0 : ℝ) < v := by exact_mod_cast hv
    rw [Real.log_div (by positivity : (u : ℝ) ≠ 0) hvr.ne']
    have hk : Real.log (v : ℝ) = (k : ℝ)*Real.log 2 := by
      simp [v, Nat.cast_pow, Real.log_pow]
    rw [hk]
    ring
  have hp : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  rcases hnorm with ⟨hlo,hhi⟩
  constructor
  · simp only [lower, Nat.cast_add, Nat.cast_mul]
    change (k : ℝ)*smallScore 2 1 + smallScore u v ≤ (scale : ℝ)*Real.log u
    nlinarith [mul_le_mul_of_nonneg_left hTwo.1 hp]
  · simp only [upper, lower, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    change (scale : ℝ)*Real.log u ≤ (k : ℝ)*smallScore 2 1 + smallScore u v+49*((k : ℝ)+1)
    nlinarith [mul_le_mul_of_nonneg_left hTwo.2 hp]

end TwoBases

#print axioms TwoBases.log_bounds
