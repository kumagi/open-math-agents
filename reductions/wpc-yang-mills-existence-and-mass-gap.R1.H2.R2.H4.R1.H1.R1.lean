import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H4.R1.H1
-- Credit: @kumagi

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Topology MeasureTheory

/-- Scalar support test at the exact rate a. The samples need not be consecutive. -/
def H1 : Prop :=
  ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ),
    (∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) ∂μ) ≤ B) →
    μ {p | 0 < time p ∧ time p < a} = 0

/-- A common exponential rate for successive Laplace differences of smeared Wilson token words.
Both the bound and the unbounded sequence of sample times may depend on the word. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ a : ℝ, 0 < a ∧ ∀ word : List (C.Token × TestFunction),
          let w := word.map (fun b =>
            (T.toLabel (T.project b.1).1 (T.project b.1).2, b.2))
          let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
          let L := fun j : ℕ => ∫ p, Real.exp (-(j : ℝ) * max (time p) 0) ∂μ
          ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
            Real.exp ((n : ℝ)*a) * (L n - L (n+1)) ≤ B

lemma time_cont : Continuous time :=
  (EuclideanSpace.proj timeAxis : Spacetime →L[ℝ] ℝ).continuous

lemma positive_meas : MeasurableSet {p | 0 < time p} :=
  measurableSet_lt measurable_const time_cont.measurable

lemma band_meas (a : ℝ) : MeasurableSet {p | 0 < time p ∧ time p < a} :=
  positive_meas.inter (measurableSet_lt time_cont.measurable measurable_const)

/-- The integral used in H1 always exists. On positive energy the integrand
is bounded by exp(n a), and the diagonal spectral measures are finite. -/
lemma tilted_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ) (n : ℕ) :
    IntegrableOn (fun p => Real.exp ((n : ℝ) * (a - time p))) {p | 0 < time p} μ := by
  have hc : Continuous (fun p => Real.exp ((n : ℝ) * (a - time p))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub time_cont))
  apply (integrable_const (μ := μ.restrict {p | 0 < time p})
    (Real.exp ((n : ℝ) * a))).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem positive_meas] with p hp
  change 0 < time p at hp
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hp.le) (by positivity)

/-- A positive mass strictly below the rate forces exponential growth. -/
lemma lower_bound (μ : Measure Spacetime) [IsFiniteMeasure μ] (a b : ℝ) (n : ℕ) :
    μ.real {p | 0 < time p ∧ time p < b} * Real.exp ((n : ℝ) * (a-b)) ≤
    ∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) ∂μ := by
  have hi := tilted_integrable μ a n
  have sub : {p | 0 < time p ∧ time p < b} ⊆ {p | 0 < time p} := fun _ h => h.1
  rw [← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const) (hi.mono_set sub) (band_meas b) ?_).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h => sub h))
  intro p hp
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp.2.le a) (by positivity)

lemma laplace_band : H1 := by
  rintro μ hf a ⟨B,h⟩
  have below (b : ℝ) (hb : b < a) : μ {p | 0 < time p ∧ time p < b} = 0 := by
    rw [← measureReal_eq_zero_iff]
    by_contra he
    let r := μ.real {p | 0 < time p ∧ time p < b}
    have hr : 0 < r := lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    have hd : 0 < r * (a-b) := mul_pos hr (sub_pos.mpr hb)
    obtain ⟨N,hN⟩ := exists_nat_gt (B / (r * (a-b)))
    obtain ⟨n,hn,hnB⟩ := h N
    have hlarge := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hl : r * ((n : ℝ) * (a-b) + 1) ≤ B :=
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le).trans
        ((lower_bound μ a b n).trans hnB)
    linarith
  let s := fun k : ℕ => {p | 0 < time p ∧ time p < a - 1 / ((k : ℝ) + 1)}
  have hz : μ (⋃ k, s k) = 0 :=
    measure_iUnion_null (fun k => below _ (sub_lt_self _ (by positivity)))
  refine measure_mono_null ?_ hz
  intro p hp
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hp.2)
  exact Set.mem_iUnion.mpr ⟨k,hp.1,by linarith⟩


/-- Conversely, absence of low energy bounds every sample by total positive mass. -/
lemma bounded_of_band (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ)
    (h : μ {p | 0 < time p ∧ time p < a} = 0) (n : ℕ) :
    (∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) ∂μ) ≤
      μ.real {p | 0 < time p} := by
  have hu : ∀ᵐ p ∂μ.restrict {p | 0 < time p}, a ≤ time p := by
    rw [ae_restrict_iff' positive_meas, ae_iff]
    simpa only [Classical.not_imp, not_le, Set.mem_ofPred_eq] using h
  have hi := tilted_integrable μ a n
  have hle : (∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) ∂μ) ≤
      ∫ _p in {p | 0 < time p}, (1 : ℝ) ∂μ := by
    apply integral_mono_ae hi (integrable_const (1 : ℝ))
    filter_upwards [hu] with p hp
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hp))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using hle

/-- The full Laplace transform uses nonnegative energy. The weight is
one on nonpositive energies, so successive differences cancel that part. -/
lemma sample_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun p => Real.exp (-(n : ℝ) * max (time p) 0)) μ := by
  have hc : Continuous (fun p => Real.exp (-(n : ℝ) * max (time p) 0)) :=
    Real.continuous_exp.comp (continuous_const.mul (time_cont.max continuous_const))
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hc.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simp) (le_max_right _ _)

lemma difference_formula (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ) (n : ℕ) :
    let L := fun j : ℕ => ∫ p, Real.exp (-(j : ℝ) * max (time p) 0) ∂μ
    Real.exp ((n : ℝ)*a) * (L n - L (n+1)) =
      ∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) *
        (1 - Real.exp (-time p)) ∂μ := by
  intro L
  unfold L
  rw [← integral_sub (sample_integrable μ n) (sample_integrable μ (n+1)),
      ← integral_const_mul]
  let f := fun p => Real.exp ((n : ℝ)*a) *
      (Real.exp (-(n : ℝ) * max (time p) 0) -
        Real.exp (-((↑(n+1) : ℝ)) * max (time p) 0))
  have he : (∫ p in {p | 0 < time p}, f p ∂μ) = ∫ p, f p ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    change ¬ 0 < time p at hp
    simp [f,max_eq_right (le_of_not_gt hp)]
  refine he.symm.trans ?_
  apply setIntegral_congr_fun positive_meas
  intro p hp
  change 0 < time p at hp
  dsimp only [f]
  rw [max_eq_left hp.le,Nat.cast_add,Nat.cast_one,
    show -((n:ℝ)+1) * time p = -(n:ℝ)*time p + -time p by ring,
    show (n:ℝ)*(a-time p) = (n:ℝ)*a + -(n:ℝ)*time p by ring,
    Real.exp_add,Real.exp_add]
  ring

lemma weighted_integrable (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ) (n : ℕ) :
    IntegrableOn (fun p => Real.exp ((n : ℝ) * (a - time p)) *
      (1 - Real.exp (-time p))) {p | 0 < time p} μ := by
  have hc : Continuous (fun p => Real.exp ((n : ℝ) * (a - time p)) *
      (1 - Real.exp (-time p))) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub time_cont))).mul
      (continuous_const.sub (Real.continuous_exp.comp time_cont.neg))
  apply (tilted_integrable μ a n).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem positive_meas] with p hp
  change 0 < time p at hp
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h))]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)

/-- Away from zero the factor contributed by taking a difference is
bounded below. Exhaust strictly positive energies by these sets. -/
lemma difference_band (scalar : H1) (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : ℝ)
    (h : let L := fun j : ℕ => ∫ p, Real.exp (-(j : ℝ) * max (time p) 0) ∂μ
         ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
           Real.exp ((n : ℝ)*a) * (L n - L (n+1)) ≤ B) :
    μ {p | 0 < time p ∧ time p < a} = 0 := by
  obtain ⟨B,hB⟩ := h
  let U := {p | 0 < time p}
  let s := {p | 0 < time p ∧ time p < a}
  have above (d : ℝ) (hd : 0 < d) : μ (s ∩ {p | d < time p}) = 0 := by
    let D := {p | d < time p}
    have hm : MeasurableSet D := measurableSet_lt measurable_const time_cont.measurable
    have sub : D ⊆ U := fun _ hp => hd.trans hp
    let c := 1 - Real.exp (-d)
    have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
    rw [← Measure.restrict_apply (band_meas a)]
    apply scalar _ a
    refine ⟨B/c,?_⟩
    intro N
    obtain ⟨n,hn,hnB⟩ := hB N
    refine ⟨n,hn,(le_div_iff₀ hc).mpr ?_⟩
    rw [difference_formula] at hnB
    rw [Measure.restrict_restrict positive_meas, Set.inter_eq_self_of_subset_right sub,
      ← integral_mul_const]
    have hi := weighted_integrable μ a n
    refine le_trans ?_ hnB
    refine (setIntegral_mono_on ((tilted_integrable μ a n).mono_set sub |>.mul_const c)
      (hi.mono_set sub) hm ?_).trans (setIntegral_mono_set hi ?_
        (Eventually.of_forall fun _ h => sub h))
    · intro p hp
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (le_of_lt hp))) _)
        (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem positive_meas] with p hp
      exact mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hp))))
  have hz : μ (⋃ k : ℕ, s ∩ {p | 1 / ((k : ℝ)+1) < time p}) = 0 :=
    measure_iUnion_null (fun k => above _ (by positivity))
  refine measure_mono_null ?_ hz
  intro p hp
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp.1
  exact Set.mem_iUnion.mpr ⟨k,hp,hk⟩

/-- The diagonal spectral mass of a measurable set is zero exactly when
the corresponding projection annihilates the vector. -/
lemma diagonal_zero_iff {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    (v : H.carrier) {s : Set Spacetime} (hs : MeasurableSet s) :
    E.diagonal v s = 0 ↔ E.projection s v = 0 := by
  have hid : E.projection s (E.projection s v) = E.projection s v := by
    rw [← ContinuousLinearMap.comp_apply, E.intersection hs hs, Set.inter_self]
  have he : inner ℂ (E.projection s v) (E.projection s v) =
      ((E.diagonal v).real s : ℂ) := by
    rw [E.diagonalIdentity hs]
    calc
      _ = inner ℂ v ((E.projection s).adjoint (E.projection s v)) :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = _ := by rw [E.selfAdjoint hs, hid]
  rw [← measureReal_eq_zero_iff, ← Complex.ofReal_eq_zero, ← he, inner_self_eq_zero]

/-- Every smeared field word lifts from a Wilson token word since reconstruction
covers the labels and represents each tag. -/
lemma words_onto {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hr : T.Reconstructed) :
    Function.Surjective (fun word : List (C.Token × TestFunction) =>
      word.map (fun b => (T.toLabel (T.project b.1).1 (T.project b.1).2, b.2))) := by
  have h : Function.Surjective (fun b : C.Token × TestFunction =>
      (T.toLabel (T.project b.1).1 (T.project b.1).2, b.2)) := by
    rintro ⟨x,f⟩
    obtain ⟨u,hu⟩ := hr.covers x
    obtain ⟨v,rfl⟩ := hr.represents u
    exact ⟨(v,f),Prod.ext hu rfl⟩
  exact h.list_map

/-- A bounded operator is determined by its action on the token words. -/
lemma detected {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hr : T.Reconstructed) (P : T.H.Operator)
    (h : ∀ word : List (C.Token × TestFunction),
      let w := word.map (fun b => (T.toLabel (T.project b.1).1 (T.project b.1).2, b.2))
      P (T.theory.fields.vector w).1 = 0) : P = 0 := by
  have hd := hr.wightman.w1.domain.denseDomain
  rw [hr.wightman.w1.domain.cyclicVacuum] at hd
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨w,rfl⟩
  obtain ⟨u,rfl⟩ := words_onto T hr w
  exact h u


/-- Every nonzero projection on a positive band has a single finite token
word as a witness. At any larger tilt its transform grows exponentially. -/
lemma obstruction {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hr : T.Reconstructed) (b : ℝ)
    (hne : T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < b} ≠ 0) :
    ∃ word : List (C.Token × TestFunction),
      let w := word.map (fun z => (T.toLabel (T.project z.1).1 (T.project z.1).2, z.2))
      let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
      ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (n : ℕ),
        c * Real.exp ((n : ℝ) * (a-b)) ≤
          ∫ p in {p | 0 < time p}, Real.exp ((n : ℝ) * (a - time p)) ∂μ := by
  have hn := mt (detected T hr _ ) hne
  obtain ⟨word,hw⟩ := not_forall.mp hn
  refine ⟨word,?_⟩
  intro w μ
  refine ⟨μ.real {p | 0 < time p ∧ time p < b}, ?_,fun a n => lower_bound μ a b n⟩
  apply lt_of_le_of_ne measureReal_nonneg
  intro he
  apply hw
  exact (diagonal_zero_iff _ _ (band_meas b)).mp ((measureReal_eq_zero_iff).mp he.symm)

/-- Sufficiency for one hierarchy at the specified rate, with no rate loss. -/
lemma from_samples (scalar : H1) {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hr : T.Reconstructed) (a : ℝ)
    (h : ∀ word : List (C.Token × TestFunction),
          let w := word.map (fun b =>
            (T.toLabel (T.project b.1).1 (T.project b.1).2, b.2))
          let μ := T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
          let L := fun j : ℕ => ∫ p, Real.exp (-(j : ℝ) * max (time p) 0) ∂μ
          ∃ B : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
            Real.exp ((n : ℝ)*a) * (L n - L (n+1)) ≤ B) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < a} = 0 := by
  apply detected T hr
  intro word w
  apply (diagonal_zero_iff _ _ (band_meas a)).mp
  exact difference_band scalar _ a (h word)

/-- Necessity follows on the very same hierarchy, with all sample times allowed. -/
lemma necessary (h : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1.H1) : H2 := by
  intro g hn hg pre
  obtain ⟨C,hC,order,ho,T,hT,hcur,hstress,k,hk⟩ := h g hn hg pre
  let a := 1 / ((k : ℝ) + 1)
  refine ⟨C,hC,order,ho,T,hT,hcur,hstress,a,by unfold a; positivity,?_⟩
  intro word w μ
  have hzero : μ {p | 0 < time p ∧ time p < a} = 0 := by
    apply (diagonal_zero_iff T.theory.energyMomentum
      (T.theory.fields.vector w).1 (band_meas a)).mpr
    unfold a
    rw [hk]
    rfl
  intro L
  refine ⟨μ.real {p | 0 < time p},fun N => ⟨N,le_rfl,?_⟩⟩
  unfold L
  rw [difference_formula]
  refine le_trans ?_ (bounded_of_band μ a hzero N)
  apply setIntegral_mono_on (weighted_integrable μ a N) (tilted_integrable μ a N) positive_meas
  exact fun _ _ => mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (Real.exp_pos _).le)

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1.H1 := by
  intro scalar sample g hn hg pre
  obtain ⟨C,hC,order,ho,T,hT,hcur,hstress,a,ha,hw⟩ := sample g hn hg pre
  have hz := from_samples scalar T hT.reconstruction a hw
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ha
  refine ⟨C,hC,order,ho,T,hT,hcur,hstress,k,?_⟩
  have sub : {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} ⊆
      {p | 0 < time p ∧ time p < a} := fun _ h => ⟨h.1,h.2.trans hk⟩
  rw [← Set.inter_eq_self_of_subset_left sub,
    ← T.theory.energyMomentum.intersection (band_meas _) (band_meas a), hz]
  simp

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H4_R1_H1_R1
