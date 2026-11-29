import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Transfer from Cesàro means to logarithmically weighted means. -/

open scoped Topology Asymptotics
open Filter Finset Asymptotics

namespace ChowlaAbel

private theorem sum_shift (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, f n) = ∑ i ∈ range N, f (i + 1) := by
  refine sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    simp only [mem_Icc] at hi hj
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨j+1, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    simp only [mem_Icc] at hi
    rw [show i - 1 + 1 = i by omega]

private noncomputable def invStep (i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ)⁻¹

private theorem invStep_sum (N : ℕ) :
    (∑ i ∈ range N, invStep (i + 1)) = (harmonic (N + 1) : ℝ) - 1 := by
  rw [harmonic, Rat.cast_sum, sum_range_succ']
  simp [invStep, add_comm]

private theorem invStep_asymptotic :
    Tendsto (fun N => ∑ i ∈ range N, invStep (i + 1)) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log ((N + 1 + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 1)))
  have hl : Tendsto (fun N : ℕ => Real.log ((N + 1 + 1 : ℕ) : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ) hlog
  apply tendsto_atTop_mono _ hl
  intro N
  rw [invStep_sum]
  exact sub_le_sub_right (log_add_one_le_harmonic (N + 1)) _

private theorem invStep_bound :
    (fun N : ℕ => ∑ i ∈ range (N - 1), invStep (i + 1)) =O[atTop] (fun N : ℕ => Real.log (N : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hnR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hnR), Real.norm_of_nonneg
    (sum_nonneg (fun i _ => by unfold invStep; positivity)), invStep_sum,
    Nat.sub_add_cancel hN, sub_le_iff_le_add']
  exact harmonic_le_one_add_log N

/-- For any real sequence, convergence to zero of the Cesàro means implies
convergence to zero of the logarithmically weighted means. -/
theorem tendsto_log_of_cesaro (f : ℕ → ℝ)
    (hCesaro : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n / (n : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  let P (N : ℕ) := ∑ i ∈ range N, f (i + 1)
  let b (i : ℕ) := (invStep i - invStep (i + 1)) * P (i + 1)
  have hP : Tendsto (fun N : ℕ => P N / (N : ℝ)) atTop (𝓝 0) :=
    hCesaro.congr (by intro N; rw [sum_shift f N])
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 (i : ℕ) : invStep (i + 1) ≠ 0 := by unfold invStep; positivity
  have hb : b =o[atTop] (fun i => invStep (i + 1)) := by
    apply isLittleO_of_tendsto (fun i hi => (h0 i hi).elim)
    apply (hP.comp (tendsto_add_atTop_nat 1)).congr
    intro i
    change P (i + 1) / ((i + 1 : ℕ) : ℝ) = b i / invStep (i + 1)
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hi2 : (0 : ℝ) < (i : ℝ) + 1 + 1 := by positivity
    dsimp [b, invStep]
    push_cast
    field_simp; ring
  have hsum := hb.sum_range (fun i => by unfold invStep; positivity) invStep_asymptotic
  have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop := by
    exact tendsto_atTop_atTop.mpr fun k => ⟨k + 1, fun n hn => by omega⟩
  have htail : Tendsto (fun N : ℕ => (∑ i ∈ range (N - 1), b i) / Real.log (N : ℝ)) atTop (𝓝 0) := by
    apply ((hsum.comp_tendsto hsub).trans_isBigO invStep_bound).tendsto_div_nhds_zero
  have hhead := hP.div_atTop hlog
  have hmain := hhead.add htail
  rw [zero_add] at hmain
  apply hmain.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [sum_shift (fun n => f n / (n : ℝ))]
  have hparts := sum_range_by_parts invStep (fun i => f (i + 1)) N
  simp only [smul_eq_mul] at hparts
  have hnorm : invStep (N - 1) * P N = P N / (N : ℝ) := by
    simp [invStep, Nat.sub_add_cancel hN, div_eq_mul_inv, mul_comm]
  have hflip : (∑ i ∈ range (N - 1), (invStep (i + 1) - invStep i) * P (i + 1)) =
      -(∑ i ∈ range (N - 1), b i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [b]
    ring
  have hw : (∑ i ∈ range N, f (i + 1) / ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ range N, invStep i * f (i + 1) := by
    apply sum_congr rfl
    intro i _
    rw [invStep, div_eq_mul_inv, mul_comm]
  rw [hw, hparts, show (∑ i ∈ range N, f (i + 1)) = P N from rfl, hnorm]
  rw [show (∑ i ∈ range (N - 1), (invStep (i + 1) - invStep i) * (∑ j ∈ range (i + 1), f (j + 1))) =
      (∑ i ∈ range (N - 1), (invStep (i + 1) - invStep i) * P (i + 1)) from rfl, hflip]
  ring

/-- A power-of-logarithm saving for the unweighted sums yields the weighted limit. -/
theorem tendsto_log_of_bound (f : ℕ → ℝ) {c C : ℝ} (hc : 0 < c)
    (hf : ∀ N : ℕ, 3 ≤ N → |∑ n ∈ Icc 1 N, f n| ≤
      C * (N : ℝ) / Real.rpow (Real.log (N : ℝ)) c) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n / (n : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  apply tendsto_log_of_cesaro
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun N : ℕ => Real.rpow (Real.log (N : ℝ)) c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hr.const_div_atTop C)
  · exact Eventually.of_forall fun N => abs_nonneg _
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simp only [Function.comp_apply, abs_div, abs_of_pos hn]
    calc
      _ ≤ (C * (N : ℝ) / Real.rpow (Real.log (N : ℝ)) c) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hf N hN) hn.le
      _ = _ := by
        rw [mul_div_right_comm, mul_div_cancel_right₀ _ hn.ne']

end ChowlaAbel
