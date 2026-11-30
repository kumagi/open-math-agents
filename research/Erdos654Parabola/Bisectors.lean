import FormalConjectures.ErdosProblems.«654»
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Geometry.Euclidean.Triangle

/-! Distinct unordered pairs have distinct perpendicular bisectors in general position. -/

namespace Erdos654Bisectors

open AffineSubspace EuclideanGeometry
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma segment_direction {a b c d : Plane} (h : perpBisector a b = perpBisector c d) :
    ∃ r : ℝ, r • (b -ᵥ a) = d -ᵥ c := by
  have he := congrArg AffineSubspace.direction h
  simp only [direction_perpBisector] at he
  have he' := congrArg (fun s : Submodule ℝ Plane => sᗮ) he
  rw [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at he'
  apply Submodule.mem_span_singleton.mp
  rw [he']
  exact Submodule.mem_span_singleton_self _

private lemma common_endpoint {s : Set Plane} (hs : InGeneralPosition s)
    {a b d : Plane} (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (had : a ≠ d) (h : perpBisector a b = perpBisector a d) : b = d := by
  by_contra hbd
  apply hs.1 ha hb hd hab hbd had
  obtain ⟨r, hr⟩ := segment_direction h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨r, by rw [hr, vsub_vadd]⟩

private lemma shared_midpoint_collinear {a b c d : Plane}
    (h : perpBisector a b = perpBisector c d)
    (hmid : midpoint ℝ a b = midpoint ℝ c d) : Collinear ℝ ({a,b,c} : Set Plane) := by
  obtain ⟨r, hr⟩ := segment_direction h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨midpoint ℝ a b, b -ᵥ a, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨-⅟(2 : ℝ), ?_⟩
    rw [eq_vadd_iff_vsub_eq, left_vsub_midpoint, neg_smul, ← neg_vsub_eq_vsub_rev b _, smul_neg]
  · refine ⟨⅟(2 : ℝ), ?_⟩
    rw [eq_vadd_iff_vsub_eq, right_vsub_midpoint]
  · refine ⟨-(⅟(2 : ℝ))*r, ?_⟩
    rw [eq_vadd_iff_vsub_eq, hmid, left_vsub_midpoint, ← neg_vsub_eq_vsub_rev d _,
      ← hr, smul_neg, mul_smul, neg_smul]

private lemma square_distance_on_bisector {a b z : Plane} (hz : z ∈ perpBisector a b) :
    dist z a ^ 2 = dist z (midpoint ℝ a b) ^ 2 + (dist a b / 2) ^ 2 := by
  have h := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z a b
  rw [← mem_perpBisector_iff_dist_eq.mp hz] at h
  linarith

private lemma common_circle_of_distinct_midpoints {a b c d : Plane}
    (h : perpBisector a b = perpBisector c d)
    (hne : midpoint ℝ a b ≠ midpoint ℝ c d) : Cospherical ({a,b,c,d} : Set Plane) := by
  let m := midpoint ℝ a b
  let k := midpoint ℝ c d
  let D := dist m k ^ 2
  let A := (dist a b / 2) ^ 2
  let C := (dist c d / 2) ^ 2
  let t : ℝ := (D+C-A)/(2*D)
  let z := AffineMap.lineMap m k t
  have hm : m ∈ perpBisector a b := midpoint_mem_perpBisector a b
  have hk : k ∈ perpBisector a b := h ▸ midpoint_mem_perpBisector c d
  have hz : z ∈ perpBisector a b := by
    rw [show z = t • (k -ᵥ m) +ᵥ m by exact AffineMap.lineMap_apply m k t]
    apply AffineSubspace.vadd_mem_of_mem_direction _ hm
    apply Submodule.smul_mem
    exact AffineSubspace.vsub_mem_direction hk hm
  have hz' : z ∈ perpBisector c d := h ▸ hz
  have hza := square_distance_on_bisector hz
  have hzc := square_distance_on_bisector hz'
  have hleft : dist z m ^ 2 = t^2 * D := by
    simp [z, D, dist_lineMap_left, Real.norm_eq_abs, mul_pow, sq_abs]
  have hright : dist z k ^ 2 = (1-t)^2 * D := by
    simp [z, D, dist_lineMap_right, Real.norm_eq_abs, mul_pow, sq_abs]
  change dist z a ^ 2 = dist z m ^ 2 + A at hza
  change dist z c ^ 2 = dist z k ^ 2 + C at hzc
  rw [hleft] at hza
  rw [hright] at hzc
  have hD : D ≠ 0 := pow_ne_zero 2 (dist_ne_zero.mpr hne)
  have hparameter : 2*t*D = D+C-A := by
    dsimp [t]
    field_simp
  have he : dist z a = dist z c := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    linear_combination hza - hzc + hparameter
  have hab := mem_perpBisector_iff_dist_eq.mp hz
  have hcd := mem_perpBisector_iff_dist_eq.mp hz'
  refine ⟨z, dist a z, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · exact (dist_comm _ _).trans (hab.symm.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (he.symm.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (hcd.symm.trans (he.symm.trans (dist_comm _ _)))

/-- In a general-position planar set, an unordered pair is determined by its bisector. -/
theorem eq_pair_of_eq_bisector {s : Set Plane} (hs : InGeneralPosition s)
    {a b c d : Plane} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : a ≠ b) (hcd : c ≠ d) (h : perpBisector a b = perpBisector c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · subst c
    exact Or.inl ⟨rfl, common_endpoint hs ha hb hd hab hcd h⟩
  by_cases had : a = d
  · subst d
    rw [perpBisector_comm c a] at h
    exact Or.inr ⟨rfl, common_endpoint hs ha hb hc hab hcd.symm h⟩
  by_cases hbc : b = c
  · subst c
    rw [perpBisector_comm a b] at h
    exact Or.inr ⟨common_endpoint hs hb ha hd hab.symm hcd h, rfl⟩
  by_cases hbd : b = d
  · subst d
    rw [perpBisector_comm a b, perpBisector_comm c b] at h
    exact Or.inl ⟨common_endpoint hs hb ha hc hab.symm hcd.symm h, rfl⟩
  exfalso
  by_cases hmid : midpoint ℝ a b = midpoint ℝ c d
  · exact hs.1 ha hb hc hab hbc hac (shared_midpoint_collinear h hmid)
  · have hn : ({a,b,c,d} : Set Plane).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hcd] <;>
        simp [hab, hac, had, hbc, hbd]
    have hsub : ({a,b,c,d} : Set Plane) ⊆ s := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    exact hs.2 _ hsub hn (common_circle_of_distinct_midpoints h hmid)

end Erdos654Bisectors

#print axioms Erdos654Bisectors.eq_pair_of_eq_bisector
