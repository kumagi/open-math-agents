import ExcursionData
import FromDecomposition

namespace A361190

open Finset
open scoped BigOperators
open OMA.S_oeis_a361190 (a)

theorem data_card (n : ℕ) :
    Nat.card (ExcursionData n) =
      ∑ r ∈ range (n+1), ∑ s ∈ range (2*n+1), Nat.card (PathWords n (r,0) (0,s)) := by
  calc
    _ = ∑ r : Fin (n+1), ∑ s : Fin (2*n+1), Nat.card (PathWords n (r,0) (0,s)) := by
      simp only [ExcursionData, Nat.card_sigma]
    _ = ∑ r : Fin (n+1), ∑ s ∈ range (2*n+1), Nat.card (PathWords n (r,0) (0,s)) := by
      apply sum_congr rfl
      intro r _
      exact Fin.sum_univ_eq_sum_range (fun s => Nat.card (PathWords n (r,0) (0,s))) (2*n+1)
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun r => ∑ s ∈ range (2*n+1), Nat.card (PathWords n (r,0) (0,s))) (n+1)

/-- The exact excursion decomposition used by the aperiodic reduction. -/
theorem word_decomposition (n : ℕ) :
    (a (n+1) : ℝ) / (2:ℝ)^(6*(n+1)) = rectangle (n+1) (2*n+1) n := by
  rw [a_eq_card_listed, ← Nat.card_congr (excursionDataEquiv n), data_card]
  unfold rectangle enterWeight exitWeight
  simp_rw [telescope, Nat.cast_sum, Finset.sum_div]

theorem endpoint_estimate (M n : ℕ) :
    rectangle M M n ≤ (a (n+1) : ℝ) / (2 : ℝ)^(6*(n+1)) ∧
    (a (n+1) : ℝ) / (2 : ℝ)^(6*(n+1)) ≤
      rectangle M M n + (64 / ((M : ℝ)+1)) * kernel (n+2) (0,0) (0,0) :=
  h1_from_decomposition word_decomposition M n

end A361190

#print axioms A361190.word_decomposition
#print axioms A361190.endpoint_estimate
