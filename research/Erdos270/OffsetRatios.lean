import PositiveDivision

/-! Integer approximation to the scaled factorial ratios with finitely many offsets. -/

namespace Erdos270Offsets

open Polynomial Finset Erdos270Division

noncomputable section

def startOffset (j c : ℕ) : ℤ := 2*(j:ℤ)-(c:ℤ)+1

def topOffsets (j c : ℕ) : Finset ℤ := Icc (startOffset j c) (2*(j:ℤ))

def bottomOffsets (j : ℕ) : Finset ℤ := (range j).image (fun r : ℕ => 2*(r:ℤ)+1)

def offsetValue (n : ℕ) (d : ℤ) : ℝ := 2*(n:ℝ)+(d:ℝ)

def ratio (n j c : ℕ) : ℝ :=
  (∏ d ∈ topOffsets j c, offsetValue n d) / ∏ d ∈ bottomOffsets j, offsetValue n d

theorem top_cardinality (j c : ℕ) : (topOffsets j c).card = c := by
  rw [topOffsets,Int.card_Icc,startOffset]
  have he : 2*(j:ℤ)+1-(2*(j:ℤ)-(c:ℤ)+1) = (c:ℤ) := by ring
  rw [he,Int.toNat_natCast]

private lemma odd_offset_injective : Function.Injective (fun r : ℕ => 2*(r:ℤ)+1) := by
  intro a b he
  change 2*(a:ℤ)+1 = 2*(b:ℤ)+1 at he
  omega

private lemma offset_card_bottom (j : ℕ) : (bottomOffsets j).card = j := by
  rw [bottomOffsets,card_image_of_injective _ odd_offset_injective,card_range]

private lemma bottom_bounds {j : ℕ} {d : ℤ} (hd : d∈bottomOffsets j) :
    1 ≤ d ∧ d < 2*(j:ℤ) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
  have := mem_range.mp hr
  omega

private lemma coeff_product_nonneg {s : Finset ℤ} {a : ℤ}
    (hs : ∀ d ∈ s, a ≤ d) : NonnegativeCoefficients (∏ d ∈ s, (X+C (d-a))) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i
    rw [prod_empty,coeff_one]
    split <;> norm_num
  | insert d t hd ih =>
    rw [prod_insert hd]
    exact coeff_mul_nonneg (coeff_X_add_nonneg (sub_nonneg.mpr (hs d (mem_insert_self _ _))))
      (ih fun x hx => hs x (mem_insert_of_mem hx))

private lemma cancel_shared (n j c : ℕ) :
    ratio n j c =
      (∏ d ∈ topOffsets j c \ bottomOffsets j, offsetValue n d) /
       ∏ d ∈ bottomOffsets j \ topOffsets j c, offsetValue n d := by
  let A := topOffsets j c
  let B := bottomOffsets j
  let F := offsetValue n
  have hA : A \ (A∩B) = A\B := by ext x; simp
  have hB : B \ (A∩B) = B\A := by ext x; simp
  have eA := prod_sdiff (f := F) (inter_subset_left : A∩B ⊆ A)
  have eB := prod_sdiff (f := F) (inter_subset_right : A∩B ⊆ B)
  rw [hA] at eA
  rw [hB] at eB
  have hp : 0 < ∏ d ∈ A∩B, F d := by
    apply prod_pos
    intro d hd
    have h : (1:ℤ) ≤ d := (bottom_bounds (mem_inter.mp hd).2).1
    have hx : (1:ℝ) ≤ d := by exact_mod_cast h
    unfold F offsetValue
    positivity
  change (∏ d ∈ A, F d)/(∏ d ∈ B, F d) = _
  rw [← eA,← eB,mul_div_mul_right _ _ hp.ne']

/-- If the numerator starts above zero, at most j offsets remain after cancellation. -/
theorem positive_top_cardinality {j c : ℕ} (hc : c ≤ 2*j) :
    (topOffsets j c \ bottomOffsets j).card ≤ j := by
  let evens := (range j).image (fun r : ℕ => 2*(r:ℤ)+2)
  have heven : (topOffsets j c \ bottomOffsets j) ⊆ evens := by
    intro d hd
    obtain ⟨ht,hb⟩ := mem_sdiff.mp hd
    have ⟨hlo,hhi⟩ := mem_Icc.mp ht
    unfold startOffset at hlo
    have hc' : (c:ℤ) ≤ 2*(j:ℤ) := by exact_mod_cast hc
    by_cases hp : d%2=0
    · let r := (d/2-1).toNat
      have hr : (r:ℤ)=d/2-1 := Int.toNat_of_nonneg (by omega)
      have hlt : r < j := by exact_mod_cast (show (r:ℤ) < j by omega)
      exact mem_image.mpr ⟨r,mem_range.mpr hlt,by omega⟩
    · exfalso
      apply hb
      let r := (d/2).toNat
      have hr : (r:ℤ)=d/2 := Int.toNat_of_nonneg (by omega)
      have hlt : r < j := by exact_mod_cast (show (r:ℤ) < j by omega)
      exact mem_image.mpr ⟨r,mem_range.mpr hlt,by omega⟩
  exact (card_le_card heven).trans ((card_image_le).trans_eq (card_range j))

/-- The scaled ratio differs from an integer by a bounded nonnegative amount. -/
theorem bounded_error_by_degree {n j c bound degree : ℕ} (hj : j ≤ bound) (hc : c ≤ bound)
    (hdegree : (topOffsets j c \ bottomOffsets j).card ≤ degree) :
    ∃ z : ℤ, 0 ≤ ratio n j c-z ∧
      ratio n j c-z ≤ (bound:ℝ)*(5*(bound:ℝ)+2)^degree/(2*(n:ℝ)+1) := by
  let A := topOffsets j c
  let B := bottomOffsets j
  let a := startOffset j c
  let y := 2*(n:ℤ)+a
  let p : ℤ[X] := ∏ d ∈ A\B, (X+C (d-a))
  let roots := (B\A).toList.map (fun d => a-d)
  let base : ℤ := 4*(bound:ℤ)+2
  let budget : ℤ := (5*(bound:ℤ)+2)^degree
  have hab (d : ℤ) (hd : d∈A) : a ≤ d ∧ d ≤ 2*(j:ℤ) := mem_Icc.mp hd
  have hp : NonnegativeCoefficients p :=
    coeff_product_nonneg (fun d hd => (hab d (mem_sdiff.mp hd).1).1)
  have peval (x : ℤ) : p.eval x = ∏ d ∈ A\B, (x+(d-a)) := by
    change (evalRingHom x) p = _
    simp only [p,map_prod]
    apply prod_congr rfl
    intro d _
    change eval x (X+C (d-a)) = _
    simp
  have hb : p.eval base ≤ budget := by
    have hcard : (A\B).card ≤ degree := hdegree
    rw [peval]
    calc
      (∏ d ∈ A\B, (base+(d-a))) ≤ ∏ _d ∈ A\B, (5*(bound:ℤ)+2) := by
        apply prod_le_prod
        · intro d hd
          have h := (hab d (mem_sdiff.mp hd).1).1
          dsimp [base]
          omega
        · intro d hd
          have h := (hab d (mem_sdiff.mp hd).1).2
          dsimp [base,a,startOffset]
          omega
      _ = (5*(bound:ℤ)+2) ^ (A\B).card := prod_const _
      _ ≤ budget := pow_le_pow_right₀ (by omega) hcard
  have hroot : ∀ r ∈ roots, 0 ≤ r ∧ 1 ≤ base-r ∧ (2*(n:ℝ)+1) ≤ (y:ℝ)-(r:ℝ) := by
    intro r hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    have hd0 := mem_toList.mp hd
    have hd1 := (mem_sdiff.mp hd0).1
    have hd2 := (mem_sdiff.mp hd0).2
    have ⟨hlo,hhi⟩ := bottom_bounds hd1
    have hda : d < a := by
      by_contra! hn
      exact hd2 (mem_Icc.mpr ⟨hn,hhi.le⟩)
    refine ⟨by omega, ?_, ?_⟩
    · dsimp [base,a,startOffset]
      omega
    · have h : (1:ℝ) ≤ d := by exact_mod_cast hlo
      dsimp [y]
      push_cast
      linarith
  have hn : (1:ℝ) ≤ 2*(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨z,hz0,hz1⟩ := at_integer p hp roots base y budget (by dsimp [base]; omega) hb
    (2*(n:ℝ)+1) hn hroot
  have hnum : ((p.eval y : ℤ) : ℝ) = ∏ d ∈ A\B, offsetValue n d := by
    rw [peval]
    push_cast
    apply prod_congr rfl
    intro d _
    simp [y, offsetValue]
  have hden : linearFactors roots y = ∏ d ∈ B\A, offsetValue n d := by
    simp only [linearFactors,roots,List.map_map,Function.comp_apply,prod_map_toList]
    apply prod_congr rfl
    intro d _
    simp [y, offsetValue]
    ring
  have he : ((p.eval y : ℤ) : ℝ)/linearFactors roots y = ratio n j c := by
    rw [hnum,hden,cancel_shared]
  rw [he] at hz0 hz1
  refine ⟨z,hz0,hz1.trans ?_⟩
  have hlen : roots.length ≤ bound := by
    simp only [roots,List.length_map,length_toList]
    exact (card_le_card sdiff_subset).trans ((offset_card_bottom j).le.trans hj)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hbudget : (0:ℝ) ≤ budget := by positivity
  have hlen' : (roots.length:ℝ) ≤ bound := by exact_mod_cast hlen
  have hm := mul_le_mul_of_nonneg_right hlen' hbudget
  simpa only [budget,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hm

/-- The scaled ratio has a nonnegative error after removing an integral part. -/
theorem bounded_error {n j c bound : ℕ} (hj : j ≤ bound) (hc : c ≤ bound) :
    ∃ z : ℤ, 0 ≤ ratio n j c-z ∧
      ratio n j c-z ≤ (bound:ℝ)*(5*(bound:ℝ)+2)^bound/(2*(n:ℝ)+1) :=
  bounded_error_by_degree hj hc
    ((card_le_card sdiff_subset).trans ((top_cardinality j c).le.trans hc))

end

end Erdos270Offsets

#print axioms Erdos270Offsets.bounded_error

#print axioms Erdos270Offsets.positive_top_cardinality
