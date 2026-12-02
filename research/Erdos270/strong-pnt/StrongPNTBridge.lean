import EntropyJump
import StrongPNT.Erdos970.PNT5_Strong

/-! Remove the PNT assumption from the jump profile using the formal strong
prime number theorem. Its effective constants are unnecessary here. -/
namespace Erdos270Jumps
open Filter

theorem verified_psi_upper (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1+δ)*x := by
  obtain ⟨c,hc,hO⟩ := Erdos970.Strong_PNT
  obtain ⟨C,hC⟩ := hO.bound
  have hz : Tendsto (fun y : ℝ => Real.exp (-c*y)) atTop (nhds 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have hdec := hz.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hsmall := ((tendsto_const_nhds (x := |C|)).mul hdec)
  rw [mul_zero] at hsmall
  filter_upwards [hC,hsmall.eventually_lt_const hδ,eventually_ge_atTop (1:ℝ)] with x hx hs hx1
  have hxp : 0 ≤ x := by linarith
  have hpsi : Erdos970.ChebyshevPsi x = Chebyshev.psi x := by
    rw [Erdos970.ChebyshevPsi, Nat.floor_add_one hxp, Nat.range_succ_eq_Icc_zero,
      Chebyshev.psi_eq_sum_Icc]
  change ‖Erdos970.ChebyshevPsi x-x‖ ≤ C*‖x*Real.exp (-c*(Real.log x)^((1:ℝ)/2))‖ at hx
  rw [hpsi,← Real.sqrt_eq_rpow] at hx
  change |Chebyshev.psi x-x| ≤ C*|x*Real.exp (-c*Real.sqrt (Real.log x))| at hx
  rw [abs_of_nonneg (mul_nonneg hxp (Real.exp_pos _).le)] at hx
  change |C| * Real.exp (-c*Real.sqrt (Real.log x)) < δ at hs
  have ha := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg hxp (Real.exp_pos (-c*Real.sqrt (Real.log x))).le)
  have hb := mul_le_mul_of_nonneg_right hs.le hxp
  have hfinal : Chebyshev.psi x-x ≤ δ*x := calc
    _ ≤ |Chebyshev.psi x-x| := le_abs_self _
    _ ≤ _ := hx
    _ ≤ _ := ha
    _ = (|C| * Real.exp (-c*Real.sqrt (Real.log x)))*x := by ring
    _ ≤ _ := hb
  linarith

theorem unconditional_jump_cost {f : ℕ → ℕ} (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f))
    (e : ℝ) (he : 0<e) :
    ∀ᶠ n in atTop, ((f (n+1)-f n:ℕ):ℝ)*Real.log n ≤
        (jumpCost ((f n:ℝ)/n)+e)*n :=
  eventual_jump_cost_of_pnt hf ht hu hr verified_psi_upper e he

#print axioms verified_psi_upper
#print axioms unconditional_jump_cost
end Erdos270Jumps
