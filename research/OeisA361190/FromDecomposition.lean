import OMAStatements.S_oeis_a361190
import EndpointTail

namespace A361190

open Finset
open scoped BigOperators
open OMA.S_oeis_a361190 (a)

theorem kernel_support {n : ℕ} {x y : Site}
    (h : y.1+n < x.1 ∨ x.2+2*n < y.2) : kernel n x y = 0 := by
  let C := box (y.1 + n + 1) (x.2 + 2*n + 1)
  rw [← partial_agrees C (show box (y.1+n+1) (x.2+2*n+1) ⊆ C from Subset.refl _)]
  exact partial_support C h

noncomputable def rectangle (R T n : ℕ) : ℝ :=
  ∑ r ∈ range R, ∑ s ∈ range T,
    enterWeight r * kernel n (r,0) (0,s) * exitWeight s

theorem rectangle_expand (n R T : ℕ) (hr : n+1 ≤ R) (hs : 2*n+1 ≤ T) :
    rectangle (n+1) (2*n+1) n = rectangle R T n := by
  unfold rectangle
  calc
    _ = ∑ r ∈ range R, ∑ s ∈ range (2*n+1),
        enterWeight r * kernel n (r,0) (0,s) * exitWeight s := by
      apply sum_subset (range_mono hr)
      intro r _ hr'
      apply sum_eq_zero
      intro s _
      have hzero : kernel n (r,0) (0,s) = 0 := kernel_support (Or.inl (by
        simp only [mem_range, not_lt] at hr'
        omega))
      rw [hzero, mul_zero, zero_mul]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      apply sum_subset (range_mono hs)
      intro s _ hs'
      have hzero : kernel n (r,0) (0,s) = 0 := kernel_support (Or.inr (by
        simp only [mem_range, not_lt] at hs'
        omega))
      rw [hzero, mul_zero, zero_mul]

theorem rectangle_restrict (n M R T : ℕ) (hr : M ≤ R) (hs : M ≤ T) :
    rectangle M M n =
      ∑ r ∈ range R, ∑ s ∈ range T,
        if M ≤ r ∨ M ≤ s then 0 else enterWeight r * kernel n (r,0) (0,s) * exitWeight s := by
  unfold rectangle
  calc
    _ = ∑ r ∈ range M, ∑ s ∈ range M,
        if M ≤ r ∨ M ≤ s then 0 else enterWeight r * kernel n (r,0) (0,s) * exitWeight s := by
      apply sum_congr rfl
      intro r hR
      apply sum_congr rfl
      intro s hS
      have hr' := mem_range.mp hR
      have hs' := mem_range.mp hS
      exact (if_neg (by omega : ¬ (M ≤ r ∨ M ≤ s))).symm
    _ = ∑ r ∈ range R, ∑ s ∈ range M,
        if M ≤ r ∨ M ≤ s then 0 else enterWeight r * kernel n (r,0) (0,s) * exitWeight s := by
      apply sum_subset (range_mono hr)
      intro r _ hr'
      simp [show M ≤ r from Nat.le_of_not_gt fun h => hr' (mem_range.mpr h)]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      apply sum_subset (range_mono hs)
      intro s _ hs'
      simp [show M ≤ s from Nat.le_of_not_gt fun h => hs' (mem_range.mpr h)]

/-- The endpoint estimate of R2 follows from the exact word decomposition. -/
theorem h1_from_decomposition
    (identity : ∀ n, (a (n+1) : ℝ) / (2 : ℝ)^(6*(n+1)) =
      rectangle (n+1) (2*n+1) n) (M n : ℕ) :
    rectangle M M n ≤ (a (n+1) : ℝ) / (2 : ℝ)^(6*(n+1)) ∧
    (a (n+1) : ℝ) / (2 : ℝ)^(6*(n+1)) ≤
      rectangle M M n + (64 / ((M : ℝ)+1)) * kernel (n+2) (0,0) (0,0) := by
  let R := max M (n+1)
  let T := max M (2*n+1)
  let tail := ∑ r ∈ range R, ∑ s ∈ range T,
    if M ≤ r ∨ M ≤ s then enterWeight r * kernel n (r,0) (0,s) * exitWeight s else 0
  have hadd : rectangle R T n = rectangle M M n + tail := by
    rw [rectangle_restrict n M R T (le_max_left _ _) (le_max_left _ _)]
    unfold rectangle tail
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    split <;> simp_all
  have hnonneg : 0 ≤ tail := by
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro s _
    split
    · exact mul_nonneg (mul_nonneg (by unfold enterWeight; positivity)
        (kernel_nonneg _ _ _)) (by unfold exitWeight; positivity)
    · rfl
  have hbound : tail ≤ (64 / (3 * ((M : ℝ)+3))) * kernel (n+2) (0,0) (0,0) :=
    tail_le_return M R T n
  have hfactor : (64 / (3 * ((M : ℝ)+3))) ≤ 64 / ((M : ℝ)+1) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) M]
  rw [identity, rectangle_expand n R T (le_max_right _ _) (le_max_right _ _), hadd]
  exact ⟨le_add_of_nonneg_right hnonneg, add_le_add_right
    (hbound.trans (mul_le_mul_of_nonneg_right hfactor (kernel_nonneg _ _ _))) _⟩

end A361190

#print axioms A361190.h1_from_decomposition
