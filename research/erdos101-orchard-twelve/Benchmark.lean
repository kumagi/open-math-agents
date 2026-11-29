import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib

/-!
Kernel-checked finite orchard benchmark from @MacChan1203, Left to Solve note #266900.
This proves finite incidences and the no-five condition, not the asymptotic Erdős101 conjecture.
-/

-- uses note #266900

open scoped EuclideanGeometry
open EuclideanGeometry

namespace FiniteIncidence

/-- The oriented determinant of three points, with the first as origin. -/
noncomputable def det (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Collinearity forces every three-point determinant to vanish. -/
theorem collinear_det_zero {A : Set ℝ²} (h : Collinear ℝ A)
    {a b c : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    det a b c = 0 := by
  obtain ⟨p, v, hv⟩ :=
    (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) A).mp h
  obtain ⟨r, rfl⟩ := hv a ha
  obtain ⟨s, rfl⟩ := hv b hb
  obtain ⟨t, rfl⟩ := hv c hc
  simp only [det, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A bound on each pair-determinant fiber rules out five collinear image points.
No injectivity assumption on the finite indexing map is required. -/
theorem nonCollinearFor_five_of_pair_fiber_bound {ι : Type*} [Finite ι]
    (P : ι → ℝ²)
    (hbound : ∀ i j : ι, i ≠ j →
      ({k : ι | det (P i) (P j) (P k) = 0} : Set ι).ncard ≤ 4) :
    NonCollinearFor 5 (Set.range P) := by
  intro A hsub hfin hcard hcol
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hfin).mp (by omega)
  obtain ⟨i, rfl⟩ := hsub ha
  obtain ⟨j, rfl⟩ := hsub hb
  have hij : i ≠ j := fun he => hab (congrArg P he)
  let F : Set ι := {k | det (P i) (P j) (P k) = 0}
  have hAF : A ⊆ P '' F := by
    intro c hc
    obtain ⟨k, rfl⟩ := hsub hc
    exact ⟨k, collinear_det_zero hcol ha hb hc, rfl⟩
  have hle : A.ncard ≤ F.ncard :=
    (Set.ncard_le_ncard hAF (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite F))
  have hF : F.ncard ≤ 4 := hbound i j hij
  omega

/-- An integer coordinate pair embedded in the Euclidean plane. -/
noncomputable def intPoint (p : ℤ × ℤ) : ℝ² :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

/-- The decidable integer determinant used for finite incidence enumeration. -/
def intDet (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem det_intPoint (a b c : ℤ × ℤ) :
    det (intPoint a) (intPoint b) (intPoint c) = (intDet a b c : ℝ) := by
  simp [det, intPoint, intDet, Int.cast_sub, Int.cast_mul]

/-- A directly computable finite integer incidence certificate implies the real no-five property. -/
theorem nonCollinearFor_five_of_int_pair_bound {ι : Type*} [Fintype ι]
    (P : ι → ℤ × ℤ)
    (hbound : ∀ i j : ι, i ≠ j →
      (Finset.univ.filter (fun k => intDet (P i) (P j) (P k) = 0)).card ≤ 4) :
    NonCollinearFor 5 (Set.range (fun i => intPoint (P i))) := by
  apply nonCollinearFor_five_of_pair_fiber_bound
  intro i j hij
  have he : ({k : ι | det (intPoint (P i)) (intPoint (P j)) (intPoint (P k)) = 0} : Set ι) =
      ↑(Finset.univ.filter (fun k => intDet (P i) (P j) (P k) = 0)) := by
    ext k
    simp [det_intPoint]
  rw [he, Set.ncard_coe_finset]
  exact hbound i j hij

end FiniteIncidence

namespace CarrierCount

/-- The coordinate determinant characterizes a line through two distinct points. -/
lemma mem_affineSpan_pair_iff_det_eq_zero (a b c : ℝ²) (hab : a ≠ b) :
    c ∈ affineSpan ℝ {a, b} ↔
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  constructor
  · intro hc
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · intro hd
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    by_cases h0 : b 0 - a 0 = 0
    · have h1 : b 1 - a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i
        · change a 0 = b 0
          exact (sub_eq_zero.mp h0).symm
        · change a 1 = b 1
          exact (sub_eq_zero.mp h1).symm
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i <;>
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · change (c 1 - a 1) / (b 1 - a 1) * (b 0 - a 0) + a 0 = c 0
        rw [h0, mul_zero, zero_add]
        have : c 0 - a 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
          exact (mul_eq_zero.mp hd).resolve_left h1
        linarith
      · change (c 1 - a 1) / (b 1 - a 1) * (b 1 - a 1) + a 1 = c 1
        field_simp
        ring
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i <;>
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · change (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = c 0
        field_simp
        ring
      · change (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = c 1
        field_simp
        nlinarith

lemma linesWithPointsFor_finite {k : ℕ} {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  refine ((hS.prod hS).image (fun pq : ℝ² × ℝ² =>
    affineSpan ℝ {pq.1, pq.2})).subset ?_
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

lemma intersection_eq_image {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ℝ²) (C : Finset ι) (L : AffineSubspace ℝ ℝ²)
    (hC : ∀ t, t ∈ C ↔ P t ∈ L) :
    (L : Set ℝ²) ∩ Set.range P = P '' (C : Set ι) := by
  ext x
  constructor
  · rintro ⟨hx, t, rfl⟩
    exact ⟨t, (hC t).mpr hx, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(hC t).mp ht, ⟨t, rfl⟩⟩

/-- Distinct index masks representing determined lines give distinct counted lines. -/
theorem card_le_linesWithPointsFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → ℝ²) (hP : Function.Injective P) (Cs : Finset (Finset ι)) (k : ℕ)
    (hcard : ∀ C ∈ Cs, C.card = k)
    (hrep : ∀ C ∈ Cs, ∃ i j : ι, i ≠ j ∧
      ∀ t, t ∈ C ↔ P t ∈ affineSpan ℝ {P i, P j}) :
    Cs.card ≤ (linesWithPointsFor k (Set.range P)).ncard := by
  classical
  have hex : ∀ C : Cs, ∃ L : AffineSubspace ℝ ℝ²,
      L ∈ linesWithPointsFor k (Set.range P) ∧ ∀ t, t ∈ C.val ↔ P t ∈ L := by
    intro C
    obtain ⟨i, j, hij, hfib⟩ := hrep C.val C.property
    refine ⟨affineSpan ℝ {P i, P j}, ⟨?_, ?_⟩, hfib⟩
    · exact ⟨P i, ⟨i, rfl⟩, P j, ⟨j, rfl⟩, hP.ne hij, rfl⟩
    · rw [intersection_eq_image P C.val _ hfib,
        Set.ncard_image_of_injective _ hP, Set.ncard_coe_finset]
      exact hcard C.val C.property
  choose L hL hfib using hex
  have hinj : Function.Injective L := by
    intro C D hCD
    apply Subtype.ext
    apply Finset.ext
    intro t
    rw [hfib C t, hfib D t, hCD]
  have hle := Set.ncard_le_ncard_of_injOn L
    (fun C (_ : C ∈ (Set.univ : Set Cs)) => hL C)
    hinj.injOn (linesWithPointsFor_finite (Set.finite_range P))
  simpa using hle

#print axioms card_le_linesWithPointsFor

end CarrierCount

namespace OrchardTwelve

def point : Fin 12 → ℤ × ℤ :=
  ![(0,0), (6,24), (10,20), (10,40), (15,15), (15,30),
    (15,60), (15,150), (20,20), (20,40), (24,24), (30,0)]

def det (i j k : Fin 12) : ℤ :=
  (point j).1 * (point k).2 - (point j).1 * (point i).2 -
  (point i).1 * (point k).2 - (point j).2 * (point k).1 +
  (point j).2 * (point i).1 + (point i).2 * (point k).1

def mask (i j : Fin 12) : Finset (Fin 12) :=
  Finset.univ.filter (fun k => det i j k = 0)

def carriers : Finset (Finset (Fin 12)) :=
  ((Finset.univ : Finset (Fin 12 × Fin 12)).filter
    (fun ij => ij.1 < ij.2)).image (fun ij => mask ij.1 ij.2)

set_option maxRecDepth 100000 in
theorem point_injective : Function.Injective point := by decide

set_option maxRecDepth 100000 in
theorem pair_cap : ∀ i j : Fin 12, i ≠ j → (mask i j).card ≤ 4 := by decide

set_option maxRecDepth 100000 in
theorem four_count : (carriers.filter (fun C => C.card = 4)).card = 7 := by decide

set_option maxRecDepth 100000 in
theorem ordinary_count : (carriers.filter (fun C => C.card = 2)).card = 24 := by decide

set_option maxRecDepth 100000 in
theorem carrier_count : carriers.card = 31 := by decide

#print axioms point_injective
#print axioms pair_cap
#print axioms four_count
#print axioms ordinary_count
#print axioms carrier_count

end OrchardTwelve

namespace OrchardTwelve

theorem det_eq_intDet (i j k : Fin 12) :
    det i j k = FiniteIncidence.intDet (point i) (point j) (point k) := by
  unfold det FiniteIncidence.intDet
  ring

noncomputable def realPoint (i : Fin 12) : ℝ² := FiniteIncidence.intPoint (point i)

theorem no_five : EuclideanGeometry.NonCollinearFor 5 (Set.range realPoint) := by
  apply FiniteIncidence.nonCollinearFor_five_of_int_pair_bound point
  intro i j hij
  simpa only [mask, det_eq_intDet] using pair_cap i j hij

#print axioms no_five

theorem realPoint_injective : Function.Injective realPoint := by
  intro i j h
  apply point_injective
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  change ((point i).1 : ℝ) = ((point j).1 : ℝ) at h0
  change ((point i).2 : ℝ) = ((point j).2 : ℝ) at h1
  exact Prod.ext (Int.cast_inj.mp h0) (Int.cast_inj.mp h1)

theorem twelve_points : (Set.range realPoint).ncard = 12 := by
  rw [Set.ncard_range_of_injective realPoint_injective]
  simp

theorem mask_iff_on_line (i j k : Fin 12) (hij : i ≠ j) :
    k ∈ mask i j ↔ realPoint k ∈ affineSpan ℝ {realPoint i, realPoint j} := by
  rw [CarrierCount.mem_affineSpan_pair_iff_det_eq_zero _ _ _
    (realPoint_injective.ne hij)]
  change k ∈ mask i j ↔ FiniteIncidence.det
    (FiniteIncidence.intPoint (point i)) (FiniteIncidence.intPoint (point j))
      (FiniteIncidence.intPoint (point k)) = 0
  rw [FiniteIncidence.det_intPoint]
  simp [mask, det_eq_intDet]

theorem at_least_seven_four_lines :
    7 ≤ (linesWithPointsFor 4 (Set.range realPoint)).ncard := by
  rw [← four_count]
  apply CarrierCount.card_le_linesWithPointsFor realPoint realPoint_injective
  · intro C hC
    exact (Finset.mem_filter.mp hC).2
  · intro C hC
    have hCcar := (Finset.mem_filter.mp hC).1
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hCcar
    have hlt : i < j := (Finset.mem_filter.mp hij).2
    exact ⟨i,j,ne_of_lt hlt, fun k => mask_iff_on_line i j k (ne_of_lt hlt)⟩

/-- A genuine finite real-plane benchmark, not an asymptotic statement. -/
theorem finite_benchmark : ∃ S : Set ℝ², S.Finite ∧ S.ncard = 12 ∧
    NonCollinearFor 5 S ∧ 7 ≤ (linesWithPointsFor 4 S).ncard :=
  ⟨Set.range realPoint, Set.finite_range realPoint, twelve_points,
    no_five, at_least_seven_four_lines⟩

#print axioms finite_benchmark

end OrchardTwelve
