import JumpBound

/-! Factorial gap and tail estimates for the variable jump-time Cantor construction. -/
namespace Erdos270Staircase

noncomputable def weight (n h : ℕ) : ℝ := 1/((n+1).ascFactorial h:ℝ)

theorem positive (n h : ℕ) : 0 < weight n h := by
  unfold weight
  positivity

theorem step (n h : ℕ) : weight n (h+1) = weight n h / (n+h+1:ℕ) := by
  unfold weight
  rw [Nat.ascFactorial_succ, Nat.cast_mul]
  push_cast
  rw [show (n:ℝ)+1+h=n+h+1 by ring]
  simp [div_eq_mul_inv,mul_comm]

theorem antitone_index (h : ℕ) : Antitone (fun n => weight n h) := by
  intro n m hnm
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.ascFactorial_le h (Nat.succ_le_succ hnm))

theorem digit_gap (n h : ℕ) (hn : 1≤n) :
    weight n h / 2 ≤ weight n h - weight n (h+1) := by
  rw [step]
  have hd : (2:ℝ) ≤ ((n+h+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2≤n+h+1)
  have hcmp : weight n h / ((n+h+1:ℕ):ℝ) ≤ weight n h / 2 :=
    div_le_div_of_nonneg_left (positive n h).le (by norm_num) hd
  linarith

theorem next_block_scale (a b h : ℕ) (hab : a ≤ b) :
    weight b (h+1) ≤ weight a h / (b+h+1:ℕ) := by
  rw [step]
  exact div_le_div_of_nonneg_right (antitone_index h hab) (by positivity)

#print axioms digit_gap
#print axioms next_block_scale

end Erdos270Staircase
