import Parameter

/-! For a dense Gδ set, the digit margin is unbounded and zero infinitely often. -/

namespace SelfPowerSine

open Set

noncomputable def central : Set ℝ :=
  infinitelyOftenTarget (fun _ => 1/3) (fun _ => 2/3)

noncomputable def small : Set ℝ :=
  infinitelyOftenTarget (fun _ => 0) (fun n => 1/(n:ℝ))

noncomputable def generic : Set ℝ := central ∩ small

theorem generic_isGδ : IsGδ generic :=
  (infinitelyOftenTarget_isGδ _ _).inter (infinitelyOftenTarget_isGδ _ _)

theorem generic_dense : Dense generic := by
  have hc : Dense central := infinitelyOftenTarget_dense (by
    intro _ _
    norm_num)
  have hs : Dense small := infinitelyOftenTarget_dense (by
    intro n hn
    have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h
    exact ⟨le_refl _, by positivity, div_le_one_of_le₀ h hp.le⟩)
  exact Dense.inter_of_Gδ (infinitelyOftenTarget_isGδ _ _) (infinitelyOftenTarget_isGδ _ _) hc hs

noncomputable def paramDigit (α : ℝ) (n : ℕ) : ℤ :=
  ⌊α*(n:ℝ)^(n+1)⌋ % (n:ℤ)

theorem paramDigit_eq {α : ℝ} {n : ℕ} (hn : 2 ≤ n) (z : ℤ)
    (h : 0 ≤ α*(n:ℝ)^n-z ∧ α*(n:ℝ)^n-z < 1) :
    paramDigit α n = ⌊(n:ℝ)*(α*(n:ℝ)^n-z)⌋ := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : α*(n:ℝ)^(n+1) = (n:ℝ)*(α*(n:ℝ)^n-z) + (((n:ℤ)*z:ℤ):ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [paramDigit, he, Int.floor_add_intCast, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (Int.floor_nonneg.mpr (mul_nonneg hpos.le h.1)) (Int.floor_lt.mpr (by
    push_cast
    simpa using (mul_lt_mul_of_pos_left h.2 hpos)))

theorem generic_unbounded_and_returns {α : ℝ} (hα : α ∈ generic) :
    (∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      (B:ℤ) ≤ min (paramDigit α n) ((n:ℤ)-1-paramDigit α n)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ paramDigit α n = 0) := by
  constructor
  · intro B
    have h : α ∈ lateTarget (3*B+3) (fun _ => 1/3) (fun _ => 2/3) :=
      mem_iInter.mp hα.1 _
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨hN, ht⟩ := mem_iUnion.mp hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hN
    have hnB : 3*B+3 ≤ n := (le_max_left _ _).trans hN
    obtain ⟨z, hz⟩ := target_interval hn2 ht
    have hz1 : 1/3 < α*(n:ℝ)^n-z := by linarith [hz.1]
    have hz2 : α*(n:ℝ)^n-z < 2/3 := by linarith [hz.2]
    have hnr : (3:ℝ)*B+3 ≤ n := by exact_mod_cast hnB
    have hnp : 0 < (n:ℝ) := by positivity
    refine ⟨n, hn2, ?_⟩
    rw [paramDigit_eq hn2 z ⟨by linarith, by linarith⟩, le_min_iff]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith [mul_lt_mul_of_pos_left hz1 hnp]
    · have hu : ⌊(n:ℝ)*(α*(n:ℝ)^n-z)⌋ < (n:ℤ)-(B:ℤ) :=
        Int.floor_lt.mpr (by
          push_cast
          linarith [mul_lt_mul_of_pos_left hz2 hnp])
      omega
  · intro N
    have h : α ∈ lateTarget N (fun _ => 0) (fun n => 1/(n:ℝ)) :=
      mem_iInter.mp hα.2 N
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    obtain ⟨hN, ht⟩ := mem_iUnion.mp hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hN
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnp : 0 < (n:ℝ) := zero_lt_one.trans_le hnr
    obtain ⟨z, hz⟩ := target_interval hn2 ht
    have hz0 : 0 < α*(n:ℝ)^n-z := by linarith [hz.1]
    have hz1 : α*(n:ℝ)^n-z < 1/(n:ℝ) := by linarith [hz.2]
    have hz2 := hz1.trans_le (div_le_one_of_le₀ hnr hnp.le)
    refine ⟨n, (le_max_left _ _).trans hN, hn2, ?_⟩
    rw [paramDigit_eq hn2 z ⟨hz0.le,hz2⟩]
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨mul_nonneg hnp.le hz0.le, by
      have := (lt_div_iff₀ hnp).mp hz1
      simpa [mul_comm] using this⟩

end SelfPowerSine

#print axioms SelfPowerSine.generic_dense
#print axioms SelfPowerSine.generic_unbounded_and_returns
