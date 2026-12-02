import EntropyJump

/-! A specific monotone half-linear order with a logarithmically scaled jump
after each power of two. -/
namespace Erdos270Jumps
open Filter

def height (k : ℕ) : ℕ := 2^k / 2 + 2^k / (k+1)

def dyadicOrder (n : ℕ) : ℕ := max (n/2) (height (n-1).log2)

private lemma height_le (k : ℕ) : height k ≤ 2^k := by
  cases k with
  | zero => decide
  | succ k =>
    have h : 2^(k+1)/(k+1+1) ≤ 2^(k+1)/2 :=
      Nat.div_le_div_left (by omega) (by decide)
    unfold height
    omega

private lemma half_pow (k : ℕ) : 2^(k+1)/2=2^k := by simp [pow_succ]

private theorem height_monotone : Monotone height := by
  apply monotone_nat_of_le_succ
  intro k
  exact (height_le k).trans (show 2^k ≤ height (k+1) by unfold height; rw [half_pow]; exact Nat.le_add_right ..)

private lemma log2_mono : Monotone Nat.log2 := by
  intro i j hij
  by_cases hi : i=0
  · simp [hi]
  · exact (Nat.le_log2 (by omega : j≠0)).mpr ((Nat.log2_self_le hi).trans hij)

theorem dyadic_monotone : Monotone dyadicOrder := fun _ _ h =>
  max_le_max (Nat.div_le_div_right h) (height_monotone (log2_mono (Nat.sub_le_sub_right h 1)))

theorem dyadic_grows : Tendsto dyadicOrder atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with n hn
  exact (show b ≤ n/2 by omega).trans (le_max_left ..)

theorem dyadic_capped : ∀ᶠ n in atTop, dyadicOrder n ≤ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact max_le (Nat.div_le_self ..) ((height_le _).trans ((Nat.log2_self_le (by omega : n-1≠0)).trans (by omega)))

private lemma dyadic_before (k : ℕ) : dyadicOrder (2^(k+1))=2^k := by
  have hp : 0<2^k := by positivity
  have hl : (2^(k+1)-1).log2=k := (Nat.log2_eq_iff (by rw [pow_succ]; omega)).mpr (by
    rw [pow_succ]; omega)
  unfold dyadicOrder
  rw [half_pow,hl,max_eq_left (height_le k)]

private lemma dyadic_after (k : ℕ) :
    dyadicOrder (2^(k+1)+1) = 2^k+2^(k+1)/(k+2) := by
  unfold dyadicOrder
  rw [Nat.add_sub_cancel,Nat.log2_two_pow,height,half_pow]
  apply max_eq_right
  have hhalf : (2^(k+1)+1)/2 = 2^k := by rw [pow_succ]; omega
  rw [hhalf]
  exact Nat.le_add_right ..

private lemma large_quotient {k : ℕ} (hk : 20≤k) : 20*(k+2) ≤ 2^(k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) (k+1)]
    omega

private lemma normalized_size {k : ℕ} (hk : 20≤k) :
    9*2^(k+1) ≤ 10*(k+1)*(2^(k+1)/(k+2)) := by
  let N := 2^(k+1)
  let q := N/(k+2)
  have hq : 20 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0<k+2)).mpr (large_quotient hk)
  have hw := Nat.div_add_mod N (k+2)
  have hm := Nat.mod_lt N (by omega : 0<k+2)
  change 9*N ≤ 10*(k+1)*q
  change (k+2)*q + N%(k+2)=N at hw
  nlinarith only [hw,hm,show 0 ≤ (k:ℤ)-20 by omega,show (0:ℤ) ≤ q-20 by omega,
    mul_nonneg (show (0:ℤ) ≤ k-8 by omega) (show (0:ℤ) ≤ q-20 by omega)]

private lemma cost_half_lt : jumpCost (1/2) + 1/20 < (9/10)*Real.log 2 := by
  unfold jumpCost
  rw [show (1:ℝ)+1/2=3/2 by norm_num,Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]

/-- The new entropy coefficient excludes this explicit half-linear order. -/
theorem dyadic_irrational_of_pnt
    (pnt : ∀ δ : ℝ, 0<δ → ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1+δ)*x) :
    Irrational (Erdos270.series dyadicOrder) := by
  by_contra hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_jump_cost_of_pnt dyadic_monotone dyadic_grows
    dyadic_capped hr pnt (1/20) (by norm_num))
  let k := max 20 N
  have hk : 20≤k := le_max_left ..
  have hNk : N≤k := le_max_right ..
  have hn : N≤2^(k+1) := by
    have := large_quotient hk
    omega
  have h := hN _ hn
  rw [dyadic_before,dyadic_after] at h
  simp only [Nat.add_sub_cancel_left,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have hp : (0:ℝ)<2^k := by positivity
  have hx : (2:ℝ)^k / 2^(k+1) = 1/2 := by rw [pow_succ]; field_simp
  rw [hx] at h
  have hsize : (9:ℝ)*2^(k+1) ≤ 10*((k+1:ℕ):ℝ)*((2^(k+1)/(k+2):ℕ):ℝ) := by
    exact_mod_cast normalized_size hk
  have hlog := mul_le_mul_of_nonneg_right hsize (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have hcost := mul_lt_mul_of_pos_right cost_half_lt (show (0:ℝ)<2^(k+1) by positivity)
  linarith only [h,hlog,hcost]

#print axioms dyadic_irrational_of_pnt
end Erdos270Jumps
