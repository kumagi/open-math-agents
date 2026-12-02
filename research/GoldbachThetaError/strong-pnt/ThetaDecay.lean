import StrongPNT.Erdos970.PNT5_Strong
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Chebyshev's theta error absorbs any fixed power of a logarithm, with
standard axioms, from the strong prime number theorem. -/
namespace GoldbachThetaDecay
open Filter Chebyshev

private lemma power_exp (k : ℕ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun x : ℝ => x^k * Real.exp (-c*x)) atTop (nhds 0) := by
  simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) c hc

theorem theta_log_decay (k : ℕ) :
    Tendsto (fun x : ℝ => |theta x-x| * (Real.log x)^k/x) atTop (nhds 0) := by
  obtain ⟨c,hc,hO⟩ := Erdos970.Strong_PNT
  obtain ⟨C,hC⟩ := hO.bound
  obtain ⟨K,hK⟩ := psi_sub_theta_le_mul_sqrt
  have p1 := (tendsto_const_nhds (x:=C)).mul ((power_exp (2*k) hc).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop))
  have p2 := (tendsto_const_nhds (x:=K)).mul ((power_exp k (by norm_num : (0:ℝ)<1/2)).comp
    Real.tendsto_log_atTop)
  have hlim := p1.add p2
  simp only [mul_zero,add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (Real.log_nonneg hx) _)) (by linarith)
  · filter_upwards [eventually_ge_atTop (1:ℝ),hC] with x hx h
    have hxp : 0<x := by linarith
    have hpsi : Erdos970.ChebyshevPsi x = psi x := by
      rw [Erdos970.ChebyshevPsi,Nat.floor_add_one hxp.le,Nat.range_succ_eq_Icc_zero,psi_eq_sum_Icc]
    change ‖Erdos970.ChebyshevPsi x-x‖ ≤ C*‖x*Real.exp (-c*(Real.log x)^((1:ℝ)/2))‖ at h
    rw [hpsi,← Real.sqrt_eq_rpow] at h
    change |psi x-x| ≤ C*|x*Real.exp (-c*Real.sqrt (Real.log x))| at h
    rw [abs_of_nonneg (mul_nonneg hxp.le (Real.exp_pos _).le)] at h
    have hg : |theta x-x| ≤ K*Real.sqrt x+C*(x*Real.exp (-c*Real.sqrt (Real.log x))) := by
      calc
        _ ≤ |theta x-psi x| + |psi x-x| := abs_sub_le ..
        _ ≤ _ := add_le_add (by rw [abs_of_nonpos (sub_nonpos.mpr (theta_le_psi _)),neg_sub]; exact hK x) h
    have hslog : (Real.sqrt (Real.log x))^(2*k)=(Real.log x)^k := by
      rw [pow_mul,Real.sq_sqrt (Real.log_nonneg hx)]
    have hsqrt : Real.exp (-(1/2:ℝ)*Real.log x)*x = Real.sqrt x := by
      rw [show -(1/2:ℝ)*Real.log x = -(Real.log x*(1/2)) by ring,Real.exp_neg,
        ← Real.rpow_def_of_pos hxp,← Real.sqrt_eq_rpow]
      have hs := Real.sqrt_pos.mpr hxp
      rw [inv_mul_eq_div]
      apply (div_eq_iff hs.ne').mpr
      nlinarith [Real.sq_sqrt hxp.le]
    change _ ≤ C*((Real.sqrt (Real.log x))^(2*k)*Real.exp _) + K*((Real.log x)^k*Real.exp _)
    rw [hslog,div_le_iff₀ hxp]
    have hmul := mul_le_mul_of_nonneg_right hg (pow_nonneg (Real.log_nonneg hx) k)
    calc
      _ ≤ _ := hmul
      _ = _ := by rw [← hsqrt]; simp only [Function.comp_apply]; ring

#print axioms theta_log_decay
end GoldbachThetaDecay
