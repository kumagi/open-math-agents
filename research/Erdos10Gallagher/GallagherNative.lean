import SolutionGallagher1975
import GallagherBridgeCore

/-! The lower-density conclusion from the published Gallagher formalization. -/

namespace GallagherBridge

open LeanLab.Linnik
open Filter Finset
open scoped Classical

private theorem representation {k n : ℕ} (hn : Gallagher1975.PolignacExact k n) :
    n ∈ sumPrimeAndTwoPows k := by
  obtain ⟨p, hp, ν, _, hν⟩ := hn
  exact membership_of_exact hp ν hν

theorem lower_density (ε : ℝ) (hε : 0 < ε) :
    ∃ k, 1 - ε ≤ lowerDensity (sumPrimeAndTwoPows k) := by
  refine lower_density_from_odds Gallagher1975.PolignacExact
    (fun _ _ h => representation h) ?_ ε hε
  intro δ hδ
  obtain ⟨k, _, N₀, hN⟩ := Gallagher1975.density_tends_to_one
    Decomp1532c.theorem1_of_leaves δ hδ
  refine ⟨k, N₀, fun N h => ?_⟩
  simpa only [Gallagher1975.exceptions] using hN N h

/-- An absolute constant controls the lower-density deficit for every budget k+1. -/
theorem lower_density_quantitative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      1-C*(Real.log (2*(k : ℝ))^2/k) ≤ lowerDensity (sumPrimeAndTwoPows (k+1)) := by
  obtain ⟨C,hC⟩ := Gallagher1975.exceptions_le Decomp1532c.theorem1_of_leaves
  let D := max C 0
  have hD : 0 ≤ D := le_max_right C 0
  refine ⟨2*D, mul_nonneg (by norm_num) hD, ?_⟩
  intro k hk
  obtain ⟨N₀,hN₀⟩ := hC k hk
  let q := Real.log (2*(k : ℝ))^2/k
  have hodd : ∀ᶠ N : ℕ in atTop,
      (#{n ∈ range (N+1) | Odd n ∧ ¬ Gallagher1975.PolignacExact k n} : ℝ) ≤ D*q*N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have h : (#{n ∈ range (N+1) | Odd n ∧ ¬ Gallagher1975.PolignacExact k n} : ℝ) ≤
        C*q*N := by simpa only [Gallagher1975.exceptions, q] using hN₀ N hN
    have hq : 0 ≤ q := by dsimp [q]; positivity
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hq) (Nat.cast_nonneg _))
  have h := lower_density_odd_bound k (Gallagher1975.PolignacExact k) (fun _ h => representation h)
    (D*q) hodd
  dsimp [q] at h
  linarith only [h]

end GallagherBridge

#print axioms LeanLab.Linnik.Decomp1532c.theorem1_of_leaves
#print axioms GallagherBridge.lower_density

#print axioms GallagherBridge.lower_density_quantitative
