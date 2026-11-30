import Linear270
import Mathlib

/-! Fixed deficits from the identity order in Erdős Problem 270. -/

namespace Erdos270Deficits

open Filter Finset

private def weight (c n : ℕ) : ℚ := (n.factorial : ℚ) / (2*n-c).factorial

private noncomputable def value (a : ℕ → ℚ) : ℝ := ∑' n, (a n : ℝ)

private abbrev Converges (a : ℕ → ℚ) : Prop := Summable (fun n => (a n : ℝ))

private lemma finite_difference {a b : ℕ → ℚ} (ha : Converges a) (hb : Converges b)
    (he : ∀ᶠ n in atTop, a n = b n) : ∃ q : ℚ, value a = value b + q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have ht : (∑' n : ℕ, (a (n+N) : ℝ)) = ∑' n : ℕ, (b (n+N) : ℝ) :=
    tsum_congr fun n => congrArg (fun r : ℚ => (r : ℝ)) (hN _ (by omega))
  have hsa := ha.sum_add_tsum_nat_add N
  have hsb := hb.sum_add_tsum_nat_add N
  refine ⟨∑ n ∈ range N, (a n-b n), ?_⟩
  simp only [value, Rat.cast_sum, Rat.cast_sub, sum_sub_distrib]
  linarith

private lemma shift_converges {a : ℕ → ℚ} (ha : Converges a) :
    Converges (fun n => a (n+1)) := (summable_nat_add_iff 1).2 ha

private lemma value_shift {a : ℕ → ℚ} (ha : Converges a) :
    value (fun n => a (n+1)) = value a - a 0 := by
  have h := ha.sum_add_tsum_nat_add 1
  simp only [sum_range_one] at h
  unfold value
  linarith

private lemma converges_linear {a b : ℕ → ℚ} (ha : Converges a) (hb : Converges b)
    (x y : ℚ) : Converges (fun n => x*a n + y*b n) := by
  simpa only [Converges, Rat.cast_add, Rat.cast_mul] using
    (ha.mul_left (x : ℝ)).add (hb.mul_left (y : ℝ))

private lemma value_linear {a b : ℕ → ℚ} (ha : Converges a) (hb : Converges b)
    (x y : ℚ) : value (fun n => x*a n + y*b n) = x*value a + y*value b := by
  simp only [value, Rat.cast_add, Rat.cast_mul]
  rw [(ha.mul_left _).tsum_add (hb.mul_left _), ha.tsum_mul_left, hb.tsum_mul_left]

private lemma converges_weight (c : ℕ) : Converges (weight c) := by
  apply (summable_nat_add_iff (c+2)).mp
  have hs : Summable (fun i : ℕ => ((i : ℝ)+1)⁻¹ ^ 2) := by
    have hs := (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    simpa [add_comm, Nat.cast_add, inv_pow] using hs
  apply hs.of_nonneg_of_le
  · intro i
    unfold weight
    push_cast
    positivity
  · intro i
    let n := i+(c+2)
    have hfac : ((n+2).factorial : ℝ) ≤ ((2*n-c).factorial : ℝ) :=
      mod_cast Nat.factorial_le (show n+2 ≤ 2*n-c by dsimp [n]; omega)
    change (weight c n : ℝ) ≤ ((i : ℝ)+1)⁻¹ ^ 2
    unfold weight
    push_cast
    calc
      (n.factorial : ℝ) / (2*n-c).factorial ≤ n.factorial / (n+2).factorial :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num [Nat.factorial_pos]) hfac
      _ = 1 / (((n:ℝ)+2)*((n:ℝ)+1)) := by
        rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ n]
        push_cast
        field_simp [show (n.factorial : ℝ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne']
        ring
      _ ≤ ((i : ℝ)+1)⁻¹ ^ 2 := by
        rw [inv_pow, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have hn : (i : ℝ) ≤ n := by exact_mod_cast (show i≤n by dsimp [n]; omega)
        nlinarith

private lemma weight_one (n : ℕ) :
    2 * weight 1 (n+1) = weight 0 n + 2 * weight 0 (n+1) := by
  unfold weight
  simp only [Nat.sub_zero]
  rw [show 2*(n+1)-1 = 2*n+1 by omega,
    show 2*(n+1) = (2*n+1)+1 by omega,
    Nat.factorial_succ n, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n)]
  push_cast
  field_simp [show (n.factorial : ℚ) ≠ 0 by exact_mod_cast (Nat.factorial_pos n).ne',
    show ((2*n).factorial : ℚ) ≠ 0 by exact_mod_cast (Nat.factorial_pos (2*n)).ne']
  ring

private lemma weight_step (c n : ℕ) (hn : c+1 ≤ n) :
    2 * weight (c+2) (n+1) = weight (c+1) n + (c+2 : ℚ) * weight c n := by
  unfold weight
  rw [show 2*(n+1)-(c+2) = 2*n-c by omega,
    show 2*n-c = (2*n-(c+1))+1 by omega, Nat.factorial_succ n,
    Nat.factorial_succ (2*n-(c+1))]
  push_cast
  have hc : ((2*n-(c+1) : ℕ) : ℚ) + (c:ℚ) + 1 = 2*n := by
    exact_mod_cast (show 2*n-(c+1)+c+1 = 2*n by omega)
  field_simp [show ((2*n-(c+1)).factorial : ℚ) ≠ 0 by
    exact_mod_cast (Nat.factorial_pos (2*n-(c+1))).ne']
  linear_combination -hc

private lemma value_weight_one :
    ∃ q : ℚ, value (weight 1) = (3/2 : ℚ)*value (weight 0) + q := by
  have h0 := converges_weight 0
  have h1 := converges_weight 1
  have h := value_linear (shift_converges h1) h0 2 0
  have h' := value_linear h0 (shift_converges h0) 1 2
  obtain ⟨q,hq⟩ := finite_difference
    (converges_linear (shift_converges h1) h0 2 0)
    (converges_linear h0 (shift_converges h0) 1 2)
    (show ∀ᶠ n in atTop,
      2 * weight 1 (n+1) + 0 * weight 0 n = 1 * weight 0 n + 2 * weight 0 (n+1)
      from Eventually.of_forall fun n => by simpa using weight_one n)
  rw [h,h',value_shift h1,value_shift h0] at hq
  refine ⟨weight 1 0 - weight 0 0 + q/2, ?_⟩
  norm_num at hq ⊢
  linarith

private lemma value_weight_step (c : ℕ) :
    ∃ q : ℚ, value (weight (c+2)) =
      (value (weight (c+1)) + (c+2 : ℚ)*value (weight c))/2 + q := by
  have h0 := converges_weight c
  have h1 := converges_weight (c+1)
  have h2 := converges_weight (c+2)
  obtain ⟨q,hq⟩ := finite_difference
    (converges_linear (shift_converges h2) h0 2 0)
    (converges_linear h1 h0 1 (c+2))
    (show ∀ᶠ n in atTop, 2 * weight (c+2) (n+1) + 0 * weight c n =
       1 * weight (c+1) n + (c+2 : ℚ)*weight c n
      from eventually_atTop.mpr ⟨c+1,fun n hn => by simpa using weight_step c n hn⟩)
  rw [value_linear (shift_converges h2) h0 2 0, value_linear h1 h0 1 (c+2),
    value_shift h2] at hq
  refine ⟨weight (c+2) 0 + q/2, ?_⟩
  push_cast at hq ⊢
  linarith

private lemma positive_affine (c : ℕ) :
    ∃ a b : ℚ, 0 < a ∧ value (weight c) = a*value (weight 0)+b := by
  induction c using Nat.twoStepInduction with
  | zero => exact ⟨1,0, by norm_num, by simp⟩
  | one =>
    obtain ⟨b,hb⟩ := value_weight_one
    exact ⟨3/2,b,by norm_num,hb⟩
  | more c ih₀ ih₁ =>
    obtain ⟨a₀,b₀,ha₀,h₀⟩ := ih₀
    obtain ⟨a₁,b₁,ha₁,h₁⟩ := ih₁
    obtain ⟨q,hq⟩ := value_weight_step c
    refine ⟨(a₁+(c+2 : ℚ)*a₀)/2, (b₁+(c+2 : ℚ)*b₀)/2+q, by positivity, ?_⟩
    rw [hq,h₀,h₁]
    push_cast
    ring

private def seriesWeight (f : ℕ → ℕ) (n : ℕ) : ℚ :=
  (∏ i ∈ Icc (n+2) (n+1+f (n+1)), (i : ℚ))⁻¹

private lemma series_value (f : ℕ → ℕ) : Erdos270.series f = value (seriesWeight f) := by
  simp [Erdos270.series, value, seriesWeight, Rat.cast_prod]

private lemma series_weight_eq (f : ℕ → ℕ) (c n : ℕ) (hc : c ≤ n+1)
    (hf : f (n+1) = n+1-c) : seriesWeight f n = weight c (n+1) := by
  have hel : n+1 + (n+1-c) = 2*(n+1)-c := by omega
  have hp : (n+1).factorial * (∏ i ∈ Icc (n+2) (2*(n+1)-c), i) =
      (2*(n+1)-c).factorial := by
    rw [← prod_Ico_id_eq_factorial (n+1), ← prod_Ico_id_eq_factorial (2*(n+1)-c),
      ← Ico_add_one_right_eq_Icc, prod_Ico_consecutive _ (by omega) (by omega)]
  rw [seriesWeight,hf,hel,weight,← hp,Nat.cast_mul,Nat.cast_prod]
  field_simp [show ((n+1).factorial : ℚ) ≠ 0 by exact_mod_cast (Nat.factorial_pos (n+1)).ne',
    show (∏ i ∈ Icc (n+2) (2*(n+1)-c), (i : ℚ)) ≠ 0 by
      exact prod_ne_zero_iff.mpr fun i hi => by have := (mem_Icc.mp hi).1; norm_cast; omega]

private lemma series_converges {f : ℕ → ℕ} {c : ℕ}
    (hf : ∀ᶠ n in atTop, f n = n-c) : Converges (seriesWeight f) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  apply (summable_nat_add_iff (N+c)).mp
  apply ((summable_nat_add_iff (N+c+1)).mpr (converges_weight c)).congr
  intro i
  rw [series_weight_eq f c (i+(N+c)) (by omega) (hN _ (by omega))]
  rw [← Nat.add_assoc]

/-- An eventually fixed deficit changes the reference sum by rational scaling and translation. -/
theorem affine_of_eventually_sub (f : ℕ → ℕ) (c : ℕ)
    (hf : ∀ᶠ n in atTop, f n = n-c) :
    ∃ a b : ℚ, 0 < a ∧ Erdos270.series f = a*Erdos270.series id + b := by
  have compare (g : ℕ → ℕ) (d : ℕ) (hg : ∀ᶠ n in atTop, g n = n-d) :
      ∃ q : ℚ, Erdos270.series g = value (weight d) + q := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hg
    obtain ⟨q,hq⟩ := finite_difference (series_converges hg)
      (shift_converges (converges_weight d))
      (eventually_atTop.mpr ⟨N+d,fun n hn => series_weight_eq g d n (by omega) (hN _ (by omega))⟩)
    rw [value_shift (converges_weight d)] at hq
    refine ⟨q-weight d 0, ?_⟩
    rw [series_value,hq,Rat.cast_sub]
    ring
  obtain ⟨b₀,h₀⟩ := compare id 0 (Eventually.of_forall fun n => by simp)
  obtain ⟨a,b,ha,hab⟩ := positive_affine c
  obtain ⟨q,hq⟩ := compare f c hf
  refine ⟨a,b+q-a*b₀,ha,?_⟩
  rw [hq,hab,h₀]
  push_cast
  ring

/-- Every order that eventually has fixed deficit from the index gives an irrational series. -/
theorem irrational_of_eventually_sub (f : ℕ → ℕ) (c : ℕ)
    (hf : ∀ᶠ n in atTop, f n = n-c) : Irrational (Erdos270.series f) := by
  obtain ⟨a,b,ha,hab⟩ := affine_of_eventually_sub f c hf
  rw [hab]
  exact Irrational.add_ratCast b (OMA.Erdos270Linear.result.ratCast_mul ha.ne')

end Erdos270Deficits

#print axioms Erdos270Deficits.affine_of_eventually_sub
#print axioms Erdos270Deficits.irrational_of_eventually_sub
