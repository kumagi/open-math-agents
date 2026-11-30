import EmbeddedKernel

namespace A361190

open Finset
open scoped BigOperators

noncomputable def enterWeight (r : ℕ) : ℝ := 1 / (4 : ℝ)^(r + 2)
noncomputable def exitWeight (s : ℕ) : ℝ := 1 / (2 : ℝ)^(s + 2)

theorem choose_entrance_lower (r : ℕ) : r + 3 ≤ (r + 3).choose 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have he := Nat.choose_succ_succ' (r + 3) 1
    rw [Nat.choose_one_right] at he
    change (r + 1 + 3).choose 2 = r + 3 + (r + 3).choose 2 at he
    omega

private theorem step_enter (r : ℕ) :
    stepWeight (0,0) (r,0) = ((r+3).choose 2 : ℝ) / 4 * enterWeight r := by
  simp only [stepWeight, Nat.zero_le, Nat.sub_zero, and_self, if_true,
    show (0 : ℕ) + 2 - 0 = 2 by decide, enterWeight]
  rw [show r + 1 + 2 = r + 3 by omega, Nat.choose_symm_add (a := r + 1) (b := 2)]
  rw [show r + 1 + 1 = r + 2 by omega]
  norm_num
  ring

private theorem step_exit (s : ℕ) :
    stepWeight (0,s) (0,0) = ((s : ℝ) + 3) / 16 * exitWeight s := by
  simp only [stepWeight, Nat.zero_le, and_self, if_true,
    Nat.sub_zero, Nat.zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, exitWeight]
  norm_num
  ring

theorem endpoint_tail (M r s : ℕ) (h : M ≤ r ∨ M ≤ s) :
    enterWeight r * exitWeight s ≤
      (64 / (3 * ((M : ℝ) + 3))) * stepWeight (0,0) (r,0) * stepWeight (0,s) (0,0) := by
  have h_choose : (r : ℝ) + 3 ≤ ((r+3).choose 2 : ℝ) := by
    exact_mod_cast choose_entrance_lower r
  have h₁ : (3 : ℝ) ≤ (s : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have h₂ : (3 : ℝ) ≤ ((r+3).choose 2 : ℝ) := by linarith
  have hbound : 3 * ((M : ℝ) + 3) ≤ ((r+3).choose 2 : ℝ) * ((s : ℝ) + 3) := by
    rcases h with hr | hs
    · have hr' : (M : ℝ) ≤ r := by exact_mod_cast hr
      linarith [mul_le_mul (show (M : ℝ) + 3 ≤ ((r+3).choose 2 : ℝ) by linarith)
        h₁ (by norm_num) (by linarith : 0 ≤ ((r+3).choose 2 : ℝ))]
    · have hs' : (M : ℝ) ≤ s := by exact_mod_cast hs
      exact mul_le_mul h₂ (by linarith) (by positivity) (by linarith)
  have den : (0 : ℝ) < 3 * ((M : ℝ) + 3) := by positivity
  have hratio : (1 : ℝ) ≤ ((r+3).choose 2 : ℝ) * ((s : ℝ) + 3) /
      (3 * ((M : ℝ) + 3)) := (le_div_iff₀ den).2 (by simpa using hbound)
  have he : 0 ≤ enterWeight r * exitWeight s := by unfold enterWeight exitWeight; positivity
  rw [step_enter, step_exit]
  calc
    _ ≤ (enterWeight r * exitWeight s) *
        (((r+3).choose 2 : ℝ) * ((s : ℝ) + 3) / (3 * ((M : ℝ) + 3))) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio he
    _ = _ := by ring

/-- Contributions outside the first M entrance and exit sites vanish uniformly
after normalizing by the two-extra-step return kernel. -/
theorem tail_le_return (M R T n : ℕ) :
    (∑ r ∈ range R, ∑ s ∈ range T,
      if M ≤ r ∨ M ≤ s then enterWeight r * kernel n (r,0) (0,s) * exitWeight s else 0) ≤
      (64 / (3 * ((M : ℝ) + 3))) * kernel (n+2) (0,0) (0,0) := by
  let c : ℝ := 64 / (3 * ((M : ℝ) + 3))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∑ r ∈ range R, ∑ s ∈ range T,
        c * (stepWeight (0,0) (r,0) * kernel n (r,0) (0,s) *
            stepWeight (0,s) (0,0)) := by
      apply sum_le_sum
      intro r _
      apply sum_le_sum
      intro s _
      by_cases h : M ≤ r ∨ M ≤ s
      · rw [if_pos h]
        have hnext := mul_le_mul_of_nonneg_right (endpoint_tail M r s h)
          (kernel_nonneg n (r,0) (0,s))
        calc
          _ = (enterWeight r * exitWeight s) * kernel n (r,0) (0,s) := by ring
          _ ≤ ((64 / (3 * ((M : ℝ) + 3))) * stepWeight (0,0) (r,0) *
              stepWeight (0,s) (0,0)) * kernel n (r,0) (0,s) := hnext
          _ = _ := by dsimp only [c]; ring
      · rw [if_neg h]
        exact mul_nonneg hc (mul_nonneg (mul_nonneg (stepWeight_nonneg _ _)
          (kernel_nonneg _ _ _)) (stepWeight_nonneg _ _))
    _ = c * (∑ r ∈ range R, ∑ s ∈ range T, stepWeight (0,0) (r,0) *
        kernel n (r,0) (0,s) * stepWeight (0,s) (0,0)) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (boundary_mass_le_return R T n) hc

end A361190

#print axioms A361190.tail_le_return
