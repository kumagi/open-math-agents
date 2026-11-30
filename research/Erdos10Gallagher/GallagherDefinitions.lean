import FormalConjectures.ErdosProblems.«10»
import GallagherBridgeCore

/-! Checking that the standalone statement is definitionally the desk target. -/

theorem GallagherBridge.exact_target_equiv :
    (∀ ε > (0 : ℝ), ∃ k, 1 - ε ≤ lowerDensity (sumPrimeAndTwoPows k)) ↔
      (type_of% @Erdos10.erdos_10.variants.gallagher) :=
  Iff.rfl

#print axioms GallagherBridge.exact_target_equiv
