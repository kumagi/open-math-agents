import Mathlib

/-!
# Effective equidistribution for affine boxes

The box counting bound applies to Definition 6.1 and Example 6.3 in
Koymans and Smith, arXiv:2606.31649.
-/

namespace SelmerAffineBox

open Finset
open scoped BigOperators

/-- An interval's residue-class count differs from its expected count by at most one. -/
theorem interval_card_error (a b r v : ℤ) (hab : a ≤ b) (hr : 0 < r) :
    |((Ico a b).filter (fun i => i ≡ v [ZMOD r])).card - (((b : ℝ) - a) / r)| ≤ 1 := by
  let x : ℚ := ((a : ℚ) - v) / r
  let y : ℚ := ((b : ℚ) - v) / r
  let u := ((Ico a b).filter (fun i => i ≡ v [ZMOD r])).card
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  have hxy : x ≤ y := div_le_div_of_nonneg_right
    (by exact_mod_cast (sub_le_sub_right hab v)) hrQ.le
  have hcount : (u : ℤ) = ⌈y⌉ - ⌈x⌉ := by
    have hh := Int.Ico_filter_modEq_card a b hr v
    change (u : ℤ) = max (⌈y⌉ - ⌈x⌉) 0 at hh
    exact hh.trans (max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy)))
  have hcountQ : (u : ℚ) = (⌈y⌉ : ℚ) - (⌈x⌉ : ℚ) := by exact_mod_cast hcount
  have hwidth : y-x = ((b : ℚ)-a)/r := by dsimp [x,y]; ring
  have hQ : |(u : ℚ) - (((b : ℚ)-a)/r)| ≤ 1 := by
    rw [← hwidth, hcountQ, abs_le]
    have a₁ := Int.le_ceil x
    have a₂ := Int.ceil_lt_add_one x
    have b₁ := Int.le_ceil y
    have b₂ := Int.ceil_lt_add_one y
    constructor <;> linarith
  exact_mod_cast hQ

/-- Products of probabilities are Lipschitz in the coordinatewise ℓ¹ distance. -/
theorem prod_probability_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hfi := hf i (mem_insert_self _ _)
    have hgt j (hj : j ∈ t) := hg j (mem_insert_of_mem hj)
    have hft j (hj : j ∈ t) := hf j (mem_insert_of_mem hj)
    let F := ∏ j ∈ t, f j
    let G := ∏ j ∈ t, g j
    have hG : 0 ≤ G ∧ G ≤ 1 := ⟨prod_nonneg fun j hj => (hgt j hj).1,
      prod_le_one (fun j hj => (hgt j hj).1) (fun j hj => (hgt j hj).2)⟩
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    change |f i * F - g i * G| ≤ _
    rw [show f i * F - g i * G = f i * (F-G) + (f i - g i) * G by ring]
    calc
      _ ≤ |f i * (F-G)| + |(f i - g i) * G| := abs_add_le _ _
      _ = f i * |F-G| + |f i - g i| * G := by rw [abs_mul, abs_mul, abs_of_nonneg hfi.1, abs_of_nonneg hG.1]
      _ ≤ |F-G| + |f i - g i| :=
        add_le_add (mul_le_of_le_one_left (abs_nonneg _) hfi.2)
          (mul_le_of_le_one_right (abs_nonneg _) hG.2)
      _ ≤ _ := by have hh := ih hft hgt; linarith

/-- The integer box with coordinate endpoints included on the left. -/
noncomputable def box {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => Ico (a i) (b i))

noncomputable def boxClass {ι : Type*} [Fintype ι] [DecidableEq ι] (a b v : ι → ℤ) (r : ℤ) :
    Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => (Ico (a i) (b i)).filter (fun j => j ≡ v i [ZMOD r]))

/-- Uniform error for every residue vector and every positive modulus. -/
theorem box_equidistribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b v : ι → ℤ) (r : ℤ) (hab : ∀ i, a i < b i) (hr : 0 < r) :
    |((boxClass a b v r).card : ℝ) / (box a b).card - (1/(r : ℝ))^(Fintype.card ι)| ≤
      ∑ i, 1 / ((b i : ℝ)-a i) := by
  let t (i : ι) := Ico (a i) (b i)
  let u (i : ι) := (t i).filter (fun j => j ≡ v i [ZMOD r])
  let f (i : ι) := ((u i).card : ℝ) / (t i).card
  let g (_ : ι) := 1/(r:ℝ)
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hcard (i : ι) : ((t i).card : ℝ) = (b i : ℝ)-a i := by
    exact_mod_cast (Int.card_Ico_of_le (a i) (b i) (hab i).le)
  have hp (i : ι) : (0:ℝ) < (t i).card := by
    rw [hcard]
    exact sub_pos.mpr (by exact_mod_cast hab i)
  have hf (i : ι) (_ : i ∈ univ) : 0 ≤ f i ∧ f i ≤ 1 := by
    have hc : (u i).card ≤ (t i).card := card_filter_le _ _
    refine ⟨by dsimp [f]; positivity, ?_⟩
    exact (div_le_one (hp i)).mpr (by exact_mod_cast hc)
  have hg (i : ι) (_ : i ∈ univ) : 0 ≤ g i ∧ g i ≤ 1 := by
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact ⟨by dsimp [g]; positivity, (div_le_one hrR).mpr hr1⟩
  have hF : (∏ i, f i) = ((boxClass a b v r).card : ℝ) / (box a b).card := by
    rw [boxClass, box, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod]
    exact prod_div_distrib (fun i => ((u i).card : ℝ)) (fun i => ((t i).card : ℝ))
  have hG : (∏ i, g i) = (1/(r:ℝ))^(Fintype.card ι) := by simp [g]
  rw [← hF, ← hG]
  apply (prod_probability_error univ f g hf hg).trans
  refine sum_le_sum fun i _ => ?_
  have h := interval_card_error (a i) (b i) r (v i) (hab i).le hr
  change |((u i).card : ℝ) - (((b i : ℝ)-a i)/r)| ≤ 1 at h
  have he : f i - g i = (((u i).card : ℝ) - ((b i : ℝ)-a i)/r)/((b i : ℝ)-a i) := by
    dsimp [f,g]
    rw [hcard]
    have hne : (b i : ℝ)-a i ≠ 0 := by
      rw [← hcard]
      exact (hp i).ne'
    field_simp
  have hwidth : (0 : ℝ) < (b i : ℝ)-a i := by rw [← hcard]; exact hp i
  rw [he, abs_div, abs_of_pos hwidth]
  exact div_le_div_of_nonneg_right h hwidth.le

/-- The integer radius in a coordinate of weight `k`. -/
noncomputable def radius (H : ℝ) (k : ℕ) : ℤ :=
  ⌊H ^ ((k : ℝ)⁻¹)⌋

/-- Membership in the box agrees with the weighted height inequality. -/
theorem mem_weighted_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ) (k : ι → ℕ) (w : ι → ℤ) (hH : 0 ≤ H) (hk : ∀ i, 0 < k i) :
    w ∈ box (fun i => -radius H (k i)) (fun i => radius H (k i) + 1) ↔
      ∀ i, |(w i : ℝ)| ^ k i ≤ H := by
  simp only [box, Fintype.mem_piFinset, mem_Ico]
  apply forall_congr'
  intro i
  rw [Int.lt_add_one_iff, ← abs_le, radius, Int.le_floor, Int.cast_abs]
  rw [Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hH (by exact_mod_cast hk i),
    Real.rpow_natCast]

/-- The weighted-height discrepancy is at most the dimension times
the inverse of the shortest real radius. -/
theorem weighted_box_equidistribution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℝ) (k : ι → ℕ) (K : ℕ) (v : ι → ℤ) (r : ℤ) (hr : 0 < r)
    (hH : 1 ≤ H) (hk : ∀ i, 0 < k i) (hkK : ∀ i, k i ≤ K) :
    |((boxClass (fun i => -radius H (k i)) (fun i => radius H (k i) + 1) v r).card : ℝ) /
        (box (fun i => -radius H (k i)) (fun i => radius H (k i) + 1)).card -
        (1 / (r : ℝ)) ^ Fintype.card ι| ≤
      Fintype.card ι * (1 / H ^ ((K : ℝ)⁻¹)) := by
  have hB (i : ι) : 0 ≤ radius H (k i) := Int.floor_nonneg.mpr (by positivity)
  have hab (i : ι) : -radius H (k i) < radius H (k i) + 1 := by linarith [hB i]
  apply (box_equidistribution _ _ v r hab hr).trans
  calc
    _ ≤ ∑ _i : ι, 1 / H ^ ((K : ℝ)⁻¹) := by
      refine sum_le_sum fun i _ => ?_
      have hki : (0 : ℝ) < k i := by exact_mod_cast hk i
      have hkr : (k i : ℝ) ≤ K := by exact_mod_cast hkK i
      have hx : H ^ ((K : ℝ)⁻¹) ≤ H ^ ((k i : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_le hH (inv_anti₀ hki hkr)
      have hy := Int.lt_floor_add_one (H ^ ((k i : ℝ)⁻¹))
      have hbR : (0 : ℝ) ≤ radius H (k i) := by exact_mod_cast hB i
      change H ^ ((k i : ℝ)⁻¹) < (radius H (k i) : ℝ) + 1 at hy
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    _ = _ := by simp

/-- Squarefree prime-square congruences have the product of their uniform masses. -/
theorem squarefree_mass (a d : ℕ) (ha : Squarefree a) :
    (∏ p ∈ a.primeFactors, (1 / (p : ℝ)^2)^d) = (1 / (a : ℝ)^2)^d := by
  rw [prod_pow, prod_div_distrib, prod_const_one, prod_pow, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree ha]

/-- The mass of one residue vector over a nonzero prime-square modulus. -/
theorem residue_vector_mass (p d : ℕ) [NeZero (p^2)] :
    (1 / (Fintype.card (Fin d → ZMod (p^2)) : ℝ)) = (1 / (p : ℝ)^2)^d := by
  rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow, Nat.cast_pow, div_pow, one_pow]

/-- Equation (6.1) with exponent `1 / (2K)`, uniformly in the squarefree modulus. -/
theorem weighted_squarefree_equidistribution (H : ℝ) (d : ℕ) (k : Fin d → ℕ)
    (K : ℕ) (v : Fin d → ℤ) (a : ℕ) (ha : Squarefree a) (hH : 1 ≤ H)
    (hK : 0 < K) (hk : ∀ i, 0 < k i) (hkK : ∀ i, k i ≤ K)
    (hd : (d : ℝ) ≤ H ^ (2 * (K : ℝ))⁻¹) :
    |((boxClass (fun i => -radius H (k i)) (fun i => radius H (k i) + 1) v
        ((a : ℤ)^2)).card : ℝ) /
        (box (fun i => -radius H (k i)) (fun i => radius H (k i) + 1)).card -
        ∏ p ∈ a.primeFactors, (1 / (p : ℝ)^2)^d| ≤
      H ^ (-((2 * (K : ℝ))⁻¹)) := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha.ne_zero
  have h := weighted_box_equidistribution H k K v ((a : ℤ)^2) (by positivity)
    hH hk hkK
  rw [Fintype.card_fin, Int.cast_pow, Int.cast_natCast] at h
  rw [squarefree_mass a d ha]
  apply h.trans
  have hH0 : (0 : ℝ) ≤ H := by linarith
  let c : ℝ := (2 * (K : ℝ))⁻¹
  have hc : c * (2 : ℝ) = (K : ℝ)⁻¹ := by
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    dsimp [c]
    field_simp
  have hp : H ^ (K : ℝ)⁻¹ = (H ^ c)^2 := by
    rw [← hc, Real.rpow_mul hH0, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  change d * (1 / H ^ (K : ℝ)⁻¹) ≤ H ^ (-c)
  rw [hp, Real.rpow_neg hH0]
  calc
    _ ≤ H ^ c * (1 / (H ^ c)^2) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by
      have hp0 : H ^ c ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
      field_simp

end SelmerAffineBox

#print axioms SelmerAffineBox.interval_card_error
#print axioms SelmerAffineBox.box_equidistribution

#print axioms SelmerAffineBox.mem_weighted_box
#print axioms SelmerAffineBox.weighted_box_equidistribution
#print axioms SelmerAffineBox.squarefree_mass
#print axioms SelmerAffineBox.residue_vector_mass
#print axioms SelmerAffineBox.weighted_squarefree_equidistribution
