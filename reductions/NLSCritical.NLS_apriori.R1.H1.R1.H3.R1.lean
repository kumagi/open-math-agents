import OMAReductions.R_NLSCritical_NLS_apriori_R1_H1_R1

/-!
# Difference quotients for the two gradient norms

-- Credit: @kumagi
For the small-energy bootstrap of Colliander, Keel, Staffilani, Takaoka
and Tao (Annals of Mathematics 167, 2008), compare section 3. Use spatial
finite differences before assuming any spacetime bounds on derivatives.
The two estimates below concern nonzero translations. On short intervals
they give a uniform bound. Fatou, compactness and interpolation then
supply both integrability conclusions, including the mixed norm.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H1_R1_H3_R1

open MeasureTheory Filter Set NLSCritical
open scoped ENNReal NNReal Topology

lemma slopes (u : (EuclideanSpace ℝ (Fin 3)) → ℂ) (x : (EuclideanSpace ℝ (Fin 3))) (hx : DifferentiableAt ℝ u x) :
    Tendsto (fun h : ℝ => ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (h⁻¹ • (u (x + h • EuclideanSpace.single i 1) - u x)))
      (𝓝[>] 0) (𝓝 (fderiv ℝ u x)) := by
  let D := fderiv ℝ u x
  have rep : (∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (D (EuclideanSpace.single i 1))) = D := by
    ext v
    rw [sum_apply]
    change ∑ i : Fin 3, v i • D (EuclideanSpace.single i 1) = D v
    simp_rw [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [Pi.single_apply, mul_ite]
  change Tendsto _ _ (𝓝 D)
  rw [← rep]
  refine tendsto_finsetSum _ ?_
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) ℂ (EuclideanSpace.proj (𝕜 := ℝ) i)).continuous.tendsto
    _).comp (hx.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single i 1)).tendsto_slope_zero_right

lemma short_interval {l : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-l) l))
    (t η : ℝ) (he : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ (∫ y in Icc (t-d) (t+d) ∩ Icc (-l) l, f y) < η := by
  let g := (Icc (-l) l).indicator f
  have hg : Integrable g := hf.integrable_indicator measurableSet_Icc
  have h := hg.continuous_primitive 0
  have hc : Continuous (fun d => (∫ y in (0:ℝ)..(t+d), g y) - ∫ y in (0:ℝ)..(t-d), g y) :=
    (h.comp (continuous_const.add continuous_id)).sub (h.comp (continuous_const.sub continuous_id))
  have ev := (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).eventually
    (gt_mem_nhds (show (∫ y in (0:ℝ)..(t+0), g y) - (∫ y in (0:ℝ)..(t-0), g y) < η by simpa))
  obtain ⟨d,hsmall,hd⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
  have pos : 0 < d := hd
  refine ⟨d,pos,?_⟩
  rw [← setIntegral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : t-d ≤ t+d)]
  rw [intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable] at hsmall
  exact hsmall

lemma absorb {x y : ℝ≥0∞} (C : ℝ) (hc : 0 < C) (hx : x ≠ ⊤)
    (a : x ≤ ENNReal.ofReal C + ENNReal.ofReal C * y)
    (b : y ≤ ENNReal.ofReal (1/(2*C)) * x) :
    x ≤ ENNReal.ofReal (2*C) := by
  have h := a.trans (add_le_add_right (mul_le_mul_right b (ENNReal.ofReal C)) _)
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at h'
  have e : C * (1 / (2*C) * x.toReal) = x.toReal / 2 := by field_simp
  exact (ENNReal.le_ofReal_iff_toReal_le hx (by positivity)).mpr (by linarith)

/-- Inhomogeneous Strichartz for spatial differences. The constant can
depend on the solution (including its compact-time H¹ bound). -/
def H1 : Prop :=
  let D := fun (u : ℝ → (EuclideanSpace ℝ (Fin 3)) → ℂ) (h : ℝ) (z : ℝ × (EuclideanSpace ℝ (Fin 3))) =>
    ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (h⁻¹ • (u z.1 (z.2 + h • EuclideanSpace.single i 1) - u z.1 z.2))
  let F := fun (u : ℝ → (EuclideanSpace ℝ (Fin 3)) → ℂ) (t : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) => ((‖u t x‖^4:ℝ):ℂ) * u t x
  ∀ l > 0, ∀ s : LocalSchwartzSolution l, energy (s.u 0) ≤ 1 →
    ∃ C > 0, ∀ a b : ℝ, a < b → ∀ h : ℝ, 0 < h →
      let μ := (volume.restrict (Icc a b ∩ Icc (-l) l)).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      eLpNorm (D s.u h) (ENNReal.ofReal (10/3)) μ ≤ ENNReal.ofReal C +
        ENNReal.ofReal C * eLpNorm (D (F s.u) h) (ENNReal.ofReal (10/7)) μ

/-- Fixed-step integrability and perturbative Hölder estimate. No uniform
bound on the difference quotient itself is assumed. At step zero the
measurability requirement is automatic since the expression vanishes. -/
def H2 : Prop :=
  let D := fun (u : ℝ → (EuclideanSpace ℝ (Fin 3)) → ℂ) (h : ℝ) (z : ℝ × (EuclideanSpace ℝ (Fin 3))) =>
    ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (h⁻¹ • (u z.1 (z.2 + h • EuclideanSpace.single i 1) - u z.1 z.2))
  let F := fun (u : ℝ → (EuclideanSpace ℝ (Fin 3)) → ℂ) (t : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) => ((‖u t x‖^4:ℝ):ℂ) * u t x
  ∀ l > 0, ∀ s : LocalSchwartzSolution l, energy (s.u 0) ≤ 1 →
    ∀ ε > 0, ∃ η > 0, ∀ a b : ℝ, a < b →
      let J := Icc a b ∩ Icc (-l) l
      (∫ t in J, ∫ x, ‖s.u t x‖^10) < η →
      ∀ h : ℝ,
        let μ := (volume.restrict J).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        MemLp (D s.u h) (ENNReal.ofReal (10/3)) μ ∧
        eLpNorm (D (F s.u) h) (ENNReal.ofReal (10/7)) μ ≤
          ENNReal.ofReal ε * eLpNorm (D s.u h) (ENNReal.ofReal (10/3)) μ

lemma diagonal (h1 : H1) (h2 : H2) {l : ℝ} (hl : 0 < l)
    (s : LocalSchwartzSolution l) (he : energy (s.u 0) ≤ 1) :
    IntegrableOn (fun t => ∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (10/3:ℝ)) (Icc (-l) l) := by
  obtain ⟨C,hc,lin⟩ := h1 l hl s he
  obtain ⟨η,hη,pert⟩ := h2 l hl s he (1/(2*C)) (by positivity)
  apply LocallyIntegrableOn.integrableOn_isCompact _ isCompact_Icc
  intro t _
  obtain ⟨d,hd,small⟩ := short_interval s.L10_loc t η hη
  let J := Icc (t-d) (t+d) ∩ Icc (-l) l
  have hj : J ∈ 𝓝[Icc (-l) l] t :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)))
      self_mem_nhdsWithin
  refine ⟨J,hj,?_⟩
  have ab : t-d < t+d := by linarith
  let μ := (volume.restrict J).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  let Q := fun (h : ℝ) (z : ℝ × (EuclideanSpace ℝ (Fin 3))) =>
    ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
      (h⁻¹ • (s.u z.1 (z.2 + h • EuclideanSpace.single i 1) - s.u z.1 z.2))
  let G := fun z : ℝ × (EuclideanSpace ℝ (Fin 3)) => fderiv ℝ (s.u z.1) z.2
  have fd (h : ℝ) : MemLp (Q h) (ENNReal.ofReal (10/3)) μ :=
    (pert _ _ ab small h).1
  have lim : ∀ᵐ z ∂μ, Tendsto (fun h => Q h z) (𝓝[>] 0) (𝓝 (G z)) := by
    have jt : ∀ᵐ z ∂μ, z.1 ∈ J := Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Icc.inter measurableSet_Icc))
    filter_upwards [jt] with z hz
    refine slopes (s.u z.1) z.2 ?_
    obtain ⟨f,hf⟩ := s.schwartz z.1 hz.2
    rw [hf]
    exact f.differentiable _
  have unif : ∀ᶠ h in 𝓝[>] (0:ℝ),
      eLpNorm (Q h) (ENNReal.ofReal (10/3)) μ ≤ ENNReal.ofReal (2*C) := by
    filter_upwards [eventually_mem_nhdsWithin] with h hh
    exact absorb C hc (fd h).eLpNorm_ne_top (lin _ _ ab h hh) (pert _ _ ab small h).2
  have mg : MemLp G (ENNReal.ofReal (10/3)) μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun h => (fd h).1) lim,
     (Lp.eLpNorm_le_of_ae_tendsto unif (fun h => (fd h).1) lim).trans_lt ENNReal.ofReal_lt_top⟩
  have ig := mg.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10/3)] at ig
  exact ig.integral_prod_left

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381311
-- Credit: @kumagi
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma root_mem {f : α → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (p : ℝ) (hp : 0 < p) :
    MemLp (fun x => f x ^ (1/p)) (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff
    (hf.aestronglyMeasurable.aemeasurable.pow_const (1/p)).aestronglyMeasurable
      (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  refine hf.congr (Eventually.of_forall fun x => ?_)
  change f x = ‖f x ^ (1/p)‖ ^ p
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hn x) (1/p)), ← Real.rpow_mul (hn x),
    one_div_mul_cancel hp.ne', Real.rpow_one]

lemma mixed_bound (f : α → ℝ) (nf : ∀ x, 0 ≤ f x)
    (ha : Integrable (fun x => f x ^ (2:ℝ)) μ)
    (hb : Integrable (fun x => f x ^ (10/3:ℝ)) μ) :
    (∫ x, f x ^ (30/13:ℝ) ∂μ) ^ (13/3:ℝ) ≤
    (∫ x, f x ^ (2:ℝ) ∂μ) ^ (10/3:ℝ) * ∫ x, f x ^ (10/3:ℝ) ∂μ := by
  have hpq : Real.HolderConjugate (13/10) (13/3) := by rw [Real.holderConjugate_iff]; norm_num
  have na (x : α) := Real.rpow_nonneg (nf x) (2:ℝ)
  have nb (x : α) := Real.rpow_nonneg (nf x) (10/3:ℝ)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (na x) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (nb x) _)
    (root_mem ha na _ (by norm_num)) (root_mem hb nb _ (by norm_num))
  have prod (x : α) : (f x ^ (2:ℝ)) ^ (1/(13/10):ℝ) *
      (f x ^ (10/3:ℝ)) ^ (1/(13/3):ℝ) = f x ^ (30/13:ℝ) := by
    rw [← Real.rpow_mul (nf x), ← Real.rpow_mul (nf x),
      ← Real.rpow_add_of_nonneg (nf x) (by norm_num) (by norm_num)]
    norm_num
  simp_rw [prod, one_div, Real.rpow_inv_rpow (na _) (by norm_num : (13/10:ℝ) ≠ 0),
    Real.rpow_inv_rpow (nb _) (by norm_num : (13/3:ℝ) ≠ 0)] at hh
  have ia : 0 ≤ ∫ x, f x ^ (2:ℝ) ∂μ := integral_nonneg fun x => na x
  have ib : 0 ≤ ∫ x, f x ^ (10/3:ℝ) ∂μ := integral_nonneg fun x => nb x
  refine (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (nf x) _)
    hh (by norm_num : (0:ℝ) ≤ 13/3)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg ia _) (Real.rpow_nonneg ib _),
    ← Real.rpow_mul ia, Real.rpow_inv_rpow ib (by norm_num)]
  norm_num

lemma uniform_sq {l : ℝ} (s : LocalSchwartzSolution l) :
    ∃ M : ℝ, ∀ t ∈ Icc (-l) l, (∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (2:ℝ)) ≤ M := by
  obtain ⟨v,hv⟩ := s.C0H1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-l) l) v.continuous.continuousOn
  refine ⟨B^2, fun t ht => ?_⟩
  have b := pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2
  rw [Lp.norm_def, (Lp.memLp (v t)).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat] at b
  have he : (∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (2:ℝ)) = ∫ x, ‖v t x‖ ^ (2:ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hv t ht] with x hx
    rw [hx]
  rw [he]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at b
  norm_num at b ⊢
  exact b

-- Adapted from the time extension in PR 381311.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381311
-- Credit: @kumagi
lemma mixed_measurable {l : ℝ} (s : LocalSchwartzSolution l) (hl : 0 < l) :
    AEStronglyMeasurable (fun t => (∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (30/13:ℝ)) ^ (13/3:ℝ))
      (volume.restrict (Icc (-l) l)) := by
  let clamp := fun t => max (-l) (min t l)
  have he : Continuous (Function.uncurry (fun t => s.u (clamp t))) := by
    have hg : Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => (clamp p.1,p.2)) := by unfold clamp; fun_prop
    refine s.smooth.continuousOn.comp_continuous hg (fun p => ⟨?_,mem_univ _⟩)
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hf : StronglyMeasurable (fun t => ∫ x, ‖fderiv ℝ (s.u (clamp t)) x‖ ^ (30/13:ℝ)) := by
    apply StronglyMeasurable.integral_prod_right
    exact ((measurable_fderiv_with_param ℝ he).norm.pow_const (30/13:ℝ)).stronglyMeasurable
  refine (hf.measurable.pow_const (13/3:ℝ)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have eq : clamp t = t := by unfold clamp; rw [min_eq_left ht.2, max_eq_right ht.1]
  simp only [eq]

lemma mixed {l : ℝ} (s : LocalSchwartzSolution l) (hl : 0 < l)
    (diag : IntegrableOn (fun t => ∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (10/3:ℝ)) (Icc (-l) l)) :
    IntegrableOn (fun t => (∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (30/13:ℝ)) ^ (13/3:ℝ))
      (Icc (-l) l) := by
  obtain ⟨M,hm⟩ := uniform_sq s
  refine (diag.const_mul (M ^ (10/3:ℝ))).mono_nonneg (mixed_measurable s hl)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h (p : ℝ) (hp : 0 < p) : Integrable (fun x => ‖fderiv ℝ (s.u t) x‖ ^ p) := by
    obtain ⟨f,hf⟩ := s.schwartz t ht
    rw [hf]
    have hi := ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℂ f).memLp (ENNReal.ofReal p) volume
      ).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le] at hi
    exact hi
  refine (mixed_bound (fun x => ‖fderiv ℝ (s.u t) x‖) (fun _ => norm_nonneg _)
    (h 2 (by norm_num)) (h _ (by norm_num))).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (hm t ht) (by norm_num))
    (by positivity)

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H1_R1.H3 := by
  intro h1 h2 l hl s he r hr
  have sub : Icc (-r) r ⊆ Icc (-l) l := Icc_subset_Icc (neg_le_neg hr.2) hr.2
  have hd := diagonal h1 h2 hl s he
  exact ⟨hd.mono_set sub, (mixed s hl hd).mono_set sub⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H1_R1_H3_R1
