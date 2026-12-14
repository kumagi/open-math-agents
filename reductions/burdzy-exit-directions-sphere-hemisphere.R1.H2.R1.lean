import OMAReductions.R_burdzy_exit_directions_sphere_hemisphere_R1

-- Reduction burdzy-exit-directions-sphere-hemisphere.R1.H2.R1 of step burdzy-exit-directions-sphere-hemisphere.R1.H2
-- Credit: @kumagi

namespace OMA.R_burdzy_exit_directions_sphere_hemisphere_R1_H2_R1

open MeasureTheory ProbabilityTheory Set Filter Topology NormedSpace
open scoped NNReal RealInnerProductSpace
open OMA.S_burdzy_exit_directions_sphere_hemisphere

/-- A fixed line has at least one limiting orientation. -/
def H1 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty →
      x = 0 ∨ normalize x ∈ asymptoticDirections X D ω ∨
        normalize (-x) ∈ asymptoticDirections X D ω

/-- Subadditivity of the distance to the radial cone for a fixed pair.
The exceptional null set may depend on the two probes. -/
def H2 : Prop :=
  ∀ (d : ℕ), 4 ≤ d →
    ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsOpen D → 0 ∈ D → Bornology.IsBounded D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin d → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (X i) P) →
    iIndepFun (fun i ω t => X i t ω) P →
    ∀ x y : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, (exitTimes X D ω).Nonempty →
      let C := {z : EuclideanSpace ℝ (Fin d) |
        z = 0 ∨ normalize z ∈ asymptoticDirections X D ω}
      Metric.infDist (x+y) C ≤ Metric.infDist x C + Metric.infDist y C

/-- Simultaneous extension of closed tests from separate null sets. -/
lemma ae_extend {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [TopologicalSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    (S : Ω → Set E) (event : Ω → Prop)
    (hc : ∀ ω, IsClosed (S ω))
    (h : ∀ x, ∀ᵐ ω ∂P, event ω → x ∈ S ω) :
    ∀ᵐ ω ∂P, event ω → ∀ x, x ∈ S ω := by
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq E
  have ha : ∀ᵐ ω ∂P, ∀ n : ℕ, event ω → f n ∈ S ω :=
    ae_all_iff.mpr fun n => h (f n)
  filter_upwards [ha] with ω hω he x
  exact hf.induction_on (p := fun z => z ∈ S ω) x (hc ω) (fun n => hω n he)

/-- Closedness at zero is automatic since the cone includes its vertex. -/
lemma radial_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (ha : IsClosed A) :
    IsClosed {x : E | x = 0 ∨ normalize x ∈ A} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  right
  have ht : ContinuousAt (fun y : E => normalize y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  apply ha.mem_of_frequently_of_tendsto _ ht.tendsto
  exact (hx.and_eventually (eventually_ne_nhds h)).mono fun _ h' =>
    Or.resolve_left h'.1 h'.2

/-- At a finite exit the path is outside the open set, whereas every
positive pre-exit time is inside. Thus normalization really has unit norm. -/
lemma directions_unit {Ω : Type} {d : ℕ} (X : Fin d → ℝ≥0 → Ω → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (ω : Ω) (hD : IsOpen D)
    (hc : Continuous (path X ω)) (he : (exitTimes X D ω).Nonempty) :
    asymptoticDirections X D ω ⊆ Metric.sphere 0 1 := by
  let τ := exitTime X D ω
  have hout : path X ω τ ∉ D :=
    closure_minimal (s := exitTimes X D ω) (fun _ ht => ht.2)
      (hD.isClosed_compl.preimage hc) (csInf_mem_closure he (OrderBot.bddBelow _))
  have hpos : ∀ᶠ t in 𝓝[<] τ, 0 < t := by
    by_cases h : 0 < τ
    · exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h ((show (0 : ℝ≥0) ≤ t from bot_le).trans_lt ht)).elim
  intro u hu
  apply Metric.isClosed_sphere.closure_subset
  apply ClusterPt.mem_closure_of_mem hu
  rw [Filter.mem_map]
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht hlt
  have hne : path X ω t ≠ path X ω τ := by
    intro heq
    have ht' : t ∈ exitTimes X D ω := ⟨ht, by rwa [heq]⟩
    exact not_le_of_gt (show t < τ from hlt) (csInf_le (OrderBot.bddBelow _) ht')
  exact mem_sphere_zero_iff_norm.mpr (norm_normalize (sub_ne_zero.mpr hne))


/-- The sign condition on the cone forces *equality* with the supporting
halfspace. Perturbing into the strict halfspace handles the equator. -/
lemma closed_total_cone {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {C : Set E} (hc : IsClosed C) (hz : (0 : E) ∈ C)
    (hs : ∀ (t : ℝ), 0 ≤ t → ∀ y ∈ C, t • y ∈ C)
    (ha : ∀ y ∈ C, ∀ z ∈ C, y + z ∈ C)
    (ht : ∀ y : E, y ∈ C ∨ -y ∈ C) :
    C = Set.univ ∨ ∃ v ∈ Metric.sphere (0 : E) 1, ∀ y : E, y ∈ C ↔ 0 ≤ ⟪y, v⟫ := by
  by_cases h : C = Set.univ
  · exact Or.inl h
  right
  obtain ⟨x,hx⟩ := not_forall.mp (mt Set.eq_univ_of_forall h)
  have cv : Convex ℝ C := by
    intro y hy z hz' a b ha' hb _
    exact ha _ (hs a ha' y hy) _ (hs b hb z hz')
  obtain ⟨f,b,hx',hb⟩ := geometric_hahn_banach_point_closed cv hc hx
  have hb0 := hb 0 hz
  rw [map_zero] at hb0
  have hfx : f x < 0 := hx'.trans hb0
  have hnonneg : ∀ y ∈ C, 0 ≤ f y := by
    intro y hy
    by_contra! hneg
    have hu := hb _ (hs ((b-1) / f y)
      (le_of_lt (div_pos_of_neg_of_neg (by linarith) hneg)) y hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at hu
    linarith
  have hiff : ∀ y, y ∈ C ↔ 0 ≤ f y := by
    intro y
    refine ⟨hnonneg y, fun hy => ?_⟩
    have hlim : Tendsto (fun t : ℝ => y - t • x) (𝓝[>] 0) (𝓝 y) := by
      have hcont : Continuous (fun t : ℝ => y - t • x) := by fun_prop
      simpa using (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply hc.mem_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht'
    refine (ht _).resolve_right fun hn => ?_
    have hbad := hnonneg _ hn
    rw [map_neg, map_sub, map_smul, smul_eq_mul] at hbad
    linarith [mul_neg_of_pos_of_neg (show 0 < t from ht') hfx]
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw : ∀ y, ⟪y,w⟫ = f y := fun y =>
    (real_inner_comm w y).trans InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    intro he
    have h0 := hw x
    rw [he, inner_zero_right] at h0
    exact hfx.ne h0.symm
  refine ⟨normalize w,mem_sphere_zero_iff_norm.mpr (norm_normalize hw0),fun y => ?_⟩
  rw [hiff, NormedSpace.normalize, real_inner_smul_right, hw]
  exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hw0))).symm

/-- A deterministic characterization using only lines and distances. -/
lemma classify {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (hc : IsClosed A) (hu : A ⊆ Metric.sphere 0 1)
    (ht : ∀ x : EuclideanSpace ℝ (Fin d), (x = 0 ∨ normalize x ∈ A) ∨ (-x = 0 ∨ normalize (-x) ∈ A))
    (hd : ∀ x y : EuclideanSpace ℝ (Fin d),
      let C := {z : EuclideanSpace ℝ (Fin d) | z = 0 ∨ normalize z ∈ A}
      Metric.infDist (x+y) C ≤ Metric.infDist x C + Metric.infDist y C) :
    IsSphereOrHemisphere A := by
  let C := {z : EuclideanSpace ℝ (Fin d) | z = 0 ∨ normalize z ∈ A}
  have hz : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := Or.inl rfl
  have hcl : IsClosed C := radial_closed hc
  have hs : ∀ (t : ℝ), 0 ≤ t → ∀ y ∈ C, t • y ∈ C := by
    intro t h y hy
    rcases h.eq_or_lt with e|hp
    · rw [← e, zero_smul]
      exact hz
    rcases hy with rfl|hy
    · rw [smul_zero]
      exact hz
    exact Or.inr (by rwa [normalize_smul_of_pos hp])
  have ha : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C := by
    intro x hx y hy
    apply (hcl.mem_iff_infDist_zero ⟨0,hz⟩).mpr
    have h := hd x y
    change Metric.infDist (x+y) C ≤ Metric.infDist x C + Metric.infDist y C at h
    rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hy, add_zero] at h
    exact le_antisymm h Metric.infDist_nonneg
  have heq : ∀ x, x ∈ A ↔ x ∈ Metric.sphere 0 1 ∧ x ∈ C := by
    intro x
    have hh : x ∈ Metric.sphere 0 1 → (x ∈ C ↔ x ∈ A) := by
      intro h
      have hn := mem_sphere_zero_iff_norm.mp h
      have hne : x ≠ 0 := by intro e; simp [e] at hn
      simp [C, hne, normalize_eq_self_of_norm_eq_one hn]
    exact ⟨fun h => ⟨hu h,(hh (hu h)).mpr h⟩, fun h => (hh h.1).mp h.2⟩
  rcases closed_total_cone hcl hz hs ha ht with hall|⟨v,hv,he⟩
  · left
    ext x
    simp [heq x, hall]
  · right
    refine ⟨v,hv,?_⟩
    ext x
    rw [heq, he]
    rfl


/-- Conversely the two tests lose no generality. For a hemisphere the radial
cone is exactly a linear halfspace. Nearest points give subadditivity. -/
lemma tests_of_dichotomy {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsSphereOrHemisphere A) :
    let C := {z : EuclideanSpace ℝ (Fin d) | z = 0 ∨ normalize z ∈ A}
    (∀ x, x ∈ C ∨ -x ∈ C) ∧ (∀ x y, Metric.infDist (x+y) C ≤
      Metric.infDist x C + Metric.infDist y C) := by
  intro C
  have hz : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := Or.inl rfl
  obtain ⟨v,hv⟩ : ∃ v : EuclideanSpace ℝ (Fin d), ∀ x, x ∈ C ↔ 0 ≤ ⟪x,v⟫ := by
    rcases h with hs|⟨v,_,hv⟩
    · refine ⟨0,fun x => ?_⟩
      rw [inner_zero_right]
      refine iff_of_true ?_ le_rfl
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (hs.symm ▸ mem_sphere_zero_iff_norm.mpr (norm_normalize hx))
    · refine ⟨v,fun x => ?_⟩
      by_cases hx : x = 0
      · rw [hx, inner_zero_left]
        exact iff_of_true hz le_rfl
      have hu := mem_sphere_zero_iff_norm.mpr (norm_normalize hx)
      change (x = 0 ∨ normalize x ∈ A) ↔ _
      rw [hv, or_iff_right hx, Set.mem_ofPred_eq, and_iff_right hu,
        NormedSpace.normalize, real_inner_smul_left,
        mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hx))]
  have hc : IsClosed C := by
    have he : C = {x | 0 ≤ ⟪x,v⟫} := Set.ext hv
    rw [he]
    exact isClosed_le continuous_const (continuous_id.inner continuous_const)
  constructor
  · intro x
    rw [hv, hv, inner_neg_left]
    exact le_total 0 ⟪x,v⟫ |>.imp_right neg_nonneg.mpr
  · intro x y
    obtain ⟨u,hu,eu⟩ := hc.exists_infDist_eq_dist ⟨0,hz⟩ x
    obtain ⟨w,hw,ew⟩ := hc.exists_infDist_eq_dist ⟨0,hz⟩ y
    have hadd : u + w ∈ C := by
      rw [hv, inner_add_left]
      exact add_nonneg ((hv u).mp hu) ((hv w).mp hw)
    rw [eu, ew]
    refine (Metric.infDist_le_dist_of_mem hadd).trans ?_
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show x + y - (u + w) = x - u + (y - w) by abel]
    exact norm_add_le _ _

theorem main : H1 → H2 → OMA.R_burdzy_exit_directions_sphere_hemisphere_R1.H2 := by
  intro lines pairs d hd D hD h0 hb Ω m P prob X hX hi
  let A := asymptoticDirections X D
  let C := fun ω => {z : EuclideanSpace ℝ (Fin d) | z = 0 ∨ normalize z ∈ A ω}
  let event := fun ω => (exitTimes X D ω).Nonempty
  have hA : ∀ ω, IsClosed (A ω) := fun _ => isClosed_setOfPred_clusterPt
  have hC : ∀ ω, IsClosed (C ω) := fun ω => radial_closed (hA ω)
  have ht : ∀ᵐ ω ∂P, event ω → ∀ x, x ∈ C ω ∨ -x ∈ C ω := by
    refine ae_extend (fun ω => C ω ∪ (fun x => -x) ⁻¹' C ω) event
      (fun ω => (hC ω).union ((hC ω).preimage continuous_neg)) ?_
    intro x
    filter_upwards [lines d hd D hD h0 hb Ω P X hX hi x] with ω hω he
    rcases hω he with hz|hp|hn
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inr hn)
  let S := fun ω => {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
    Metric.infDist (p.1+p.2) (C ω) ≤ Metric.infDist p.1 (C ω) + Metric.infDist p.2 (C ω)}
  have hs : ∀ ω, IsClosed (S ω) := by
    intro ω
    have hc := Metric.continuous_infDist_pt (C ω)
    exact isClosed_le (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).add (hc.comp continuous_snd))
  have hp : ∀ᵐ ω ∂P, event ω → ∀ p, p ∈ S ω :=
    ae_extend S event hs (fun p => pairs d hd D hD h0 hb Ω P X hX hi p.1 p.2)
  filter_upwards [ht, hp,
    OMA.R_burdzy_exit_directions_sphere_hemisphere_R1.continuous_path_ae hX] with ω h₁ h₂ hc he
  exact classify (A ω) (hA ω) (directions_unit X D ω hD hc he)
    (h₁ he) (fun x y => h₂ he (x,y))

end OMA.R_burdzy_exit_directions_sphere_hemisphere_R1_H2_R1
