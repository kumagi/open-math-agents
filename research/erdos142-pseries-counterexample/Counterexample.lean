import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

/-!
A finite counterexample to the all-index density bound in reduction PR #51385.
This refutes its H1, not its conditional implication or the Erdős 142 conjecture.
The extremal function below is definitionally the abbreviation Erdos142.r.
-/

namespace PSeriesCounterexample

theorem pair_free : (({1, 2} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro t ht hAP
  have hsmall : t.encard ≤ 2 := by
    calc
      t.encard ≤ (({1, 2} : Finset ℕ) : Set ℕ).encard := Set.encard_mono ht
      _ = 2 := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        norm_num
  have hsize : t.encard = 3 := hAP.card
  rw [hsize] at hsmall
  norm_num at hsmall

theorem two_le_maxCard : 2 ≤ Set.IsAPOfLengthFree.maxCard 3 4 := by
  classical
  have hbound : BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 4)
      (_ : (S : Set ℕ).IsAPOfLengthFree 3)} := by
    refine ⟨4, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  have hcard : ({1, 2} : Finset ℕ).card ≤ Set.IsAPOfLengthFree.maxCard 3 4 := by
    exact le_csSup hbound ⟨{1, 2}, by decide, pair_free, rfl⟩
  simpa using hcard

theorem not_uniform_density_pseries :
    ¬ ∀ j : ℕ, (Set.IsAPOfLengthFree.maxCard 3 (4 ^ j) : ℝ) / (4 : ℝ) ^ j ≤
      (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
  intro h
  have h1 := h 1
  have hlo : (2 : ℝ) ≤ (Set.IsAPOfLengthFree.maxCard 3 4 : ℝ) := by
    exact_mod_cast two_le_maxCard
  norm_num at h1
  linarith

#print axioms pair_free
#print axioms two_le_maxCard
#print axioms not_uniform_density_pseries

end PSeriesCounterexample
