import GenericDigits

/-! The actual sine values have both extremes on a dense Gδ set of parameters. -/

namespace SelfPowerSine

open Set Real

noncomputable def sine (α : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) * Real.sin (π * (α*(n:ℝ)^n))

noncomputable def nearZero (r : ℕ) : Set ℝ :=
  infinitelyOftenTarget (fun _ => 0) (fun n => 1/(((r:ℝ)+1)*(n:ℝ)))

noncomputable def extremes : Set ℝ := central ∩ ⋂ r : ℕ, nearZero r

theorem nearZero_dense (r : ℕ) : Dense (nearZero r) := by
  apply infinitelyOftenTarget_dense
  intro n hn
  have hr : (1:ℝ) ≤ (r:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb : (1:ℝ) ≤ ((r:ℝ)+1)*n := by nlinarith
  refine ⟨le_refl _, by positivity, div_le_one_of_le₀ hb (zero_le_one.trans hb)⟩

theorem extremes_dense : Dense extremes := by
  apply Dense.inter_of_Gδ
  · exact infinitelyOftenTarget_isGδ _ _
  · exact IsGδ.iInter (fun _ => infinitelyOftenTarget_isGδ _ _)
  · exact infinitelyOftenTarget_dense (by intro _ _; norm_num)
  · exact dense_iInter_of_Gδ (fun _ => infinitelyOftenTarget_isGδ _ _) nearZero_dense

theorem extremes_isGδ : IsGδ extremes :=
  (infinitelyOftenTarget_isGδ _ _).inter
    (IsGδ.iInter fun _ => infinitelyOftenTarget_isGδ _ _)

private theorem sin_shift (x : ℝ) (z : ℤ) :
    |sin (π*x)| = |sin (π*(x-z))| := by
  rw [show π*(x-z) = π*x-(z:ℝ)*π by ring, sin_sub_int_mul_pi]
  simp

private theorem central_sine_lower {x : ℝ} {z : ℤ}
    (h₁ : (z:ℝ)+1/3 < x) (h₂ : x < (z:ℝ)+2/3) :
    (2/3 : ℝ) ≤ |sin (π*x)| := by
  have hz : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hd : (1/3 : ℝ) ≤ |x - round x| := by
    rw [abs_sub_round_eq_min]
    simp only [Int.fract, hz, le_min_iff]
    exact ⟨by linarith, by linarith⟩
  have hl : |π*(x-round x)| ≤ π/2 := by
    rw [abs_mul, abs_of_pos pi_pos]
    have h := mul_le_mul_of_nonneg_left (abs_sub_round x) pi_pos.le
    linarith
  have hs := mul_abs_le_abs_sin hl
  rw [abs_mul, abs_of_pos pi_pos, ← sin_shift x (round x)] at hs
  rw [show 2/π*(π*|x-round x|) = 2*|x-round x| by field_simp] at hs
  linarith

theorem extremes_oscillate {α : ℝ} (hα : α ∈ extremes) :
    (∀ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ B < |sine α n|) ∧
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ |sine α n| < ε) := by
  constructor
  · intro B N
    obtain ⟨m, hm⟩ := exists_nat_gt (3*B)
    have h : α ∈ lateTarget (max N m) (fun _ => 1/3) (fun _ => 2/3) :=
      mem_iInter.mp hα.1 _
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨hN, ht⟩ := mem_iUnion.mp hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hN
    have hm' : m ≤ n := (le_max_right N m).trans ((le_max_left _ _).trans hN)
    obtain ⟨z, hz⟩ := target_interval hn2 ht
    refine ⟨n, (le_max_left N m).trans ((le_max_left _ _).trans hN), ?_⟩
    unfold sine
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hl := mul_le_mul_of_nonneg_left (central_sine_lower hz.1 hz.2) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hnm : (m:ℝ) ≤ n := by exact_mod_cast hm'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro ε hε N
    obtain ⟨r, hr⟩ := exists_nat_gt (π/ε)
    have h : α ∈ lateTarget N (fun _ => 0) (fun n => 1/(((r:ℝ)+1)*(n:ℝ))) :=
      mem_iInter.mp (mem_iInter.mp hα.2 r) N
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨hN, ht⟩ := mem_iUnion.mp hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hN
    have hnp : 0 < (n:ℝ) := by positivity
    obtain ⟨z, hz⟩ := target_interval hn2 ht
    have hh0 : 0 < α*(n:ℝ)^n-z := by linarith [hz.1]
    have hh1 : α*(n:ℝ)^n-z < 1/(((r:ℝ)+1)*(n:ℝ)) := by linarith [hz.2]
    refine ⟨n, (le_max_left _ _).trans hN, ?_⟩
    unfold sine
    rw [abs_mul, abs_of_nonneg hnp.le, sin_shift (α*(n:ℝ)^n) z]
    have hs := abs_sin_le_abs (x := π*(α*(n:ℝ)^n-z))
    rw [abs_of_pos (mul_pos pi_pos hh0)] at hs
    refine (mul_le_mul_of_nonneg_left hs hnp.le).trans_lt ?_
    have hr' : π/ε < (r:ℝ)+1 := hr.trans_le (by linarith)
    have he : π < ε*((r:ℝ)+1) := by simpa [mul_comm] using (div_lt_iff₀ hε).mp hr'
    have hd : 0 < ((r:ℝ)+1)*(n:ℝ) := by positivity
    have ht' := (lt_div_iff₀ hd).mp hh1
    have hf : (n:ℝ) * (π * (α*(n:ℝ)^n-z)) * ((r:ℝ)+1) < π := by
      nlinarith [mul_lt_mul_of_pos_left ht' pi_pos]
    exact (lt_of_mul_lt_mul_right (hf.trans he) (by positivity))

end SelfPowerSine

#print axioms SelfPowerSine.extremes_dense
#print axioms SelfPowerSine.extremes_oscillate
