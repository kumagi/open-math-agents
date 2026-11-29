import AbelTransfer
import Mathlib.Basic.Complex.BigOperators
import OAI.NumberTheory.TwoPointCorrelations.FinalMain

/-! Transfer of the released ordinary correlation bound to the logarithmic average. -/

open scoped Topology
open Filter Finset

namespace ChowlaAbel

open OAI.TwoPointCorrelations (liouville affineSum)

/-- Specialize a saving for all nonproportional affine forms to the exact two-point
logarithmic statement, with inclusive endpoints and the Mathlib Liouville function. -/
theorem logarithmic_two_point_of_affine_saving (hSaving :
    ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
      0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
        ‖affineSum liouville liouville a₁ a₂ b₁ b₂ ⌊X⌋₊‖ ≤
          C * X / Real.rpow (Real.log X) c) (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
      Real.log (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := hSaving
  obtain ⟨C, _, hC⟩ := h 1 1 0 a (by decide) (by decide) (by simpa using (show a ≠ 0 by omega))
  apply tendsto_log_of_bound _ hc (C := C)
  intro N hN
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hh := hC (N : ℝ) hNR
  rw [Nat.floor_natCast] at hh
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa only [affineSum, liouville, one_mul, add_zero, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast] using hh

end ChowlaAbel

namespace ChowlaAbel

/-- The logarithmically averaged two-point Chowla theorem from the ordinary bound. -/
theorem logarithmic_two_point (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
      Real.log (N : ℝ)) atTop (𝓝 0) :=
  logarithmic_two_point_of_affine_saving
    OAI.OrdinaryTwoPointCorrelations.liouville_log_saving a ha

end ChowlaAbel
