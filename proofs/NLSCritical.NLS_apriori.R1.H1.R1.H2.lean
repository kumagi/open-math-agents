import OMAReductions.R_NLSCritical_NLS_apriori_R1_H1_R1
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The dual gradient bound for the three-dimensional quintic NLS

-- Credit: @kumagi
For the CKSTT bootstrap (Annals of Mathematics 167, 2008).
Compare the earlier approach described by @SultanovIlnur in PR 339284.
We differentiate the square of the real squared norm and use the
parametrized derivative measurability theorem after clamping time.
-/

open MeasureTheory Set Filter NLSCritical
open scoped ENNReal

namespace OMA.NLSQuintic

abbrev Space := EuclideanSpace ℝ (Fin 3)

lemma gradient (u : Space → ℂ) (x : Space) (h : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ (fun y => ((‖u y‖^4:ℝ):ℂ) * u y) x‖ ≤
      5 * ‖u x‖^4 * ‖fderiv ℝ u x‖ := by
  let a := fun y => ‖u y‖^2
  have ha := h.hasFDerivAt.norm_sq
  have ha' : ‖fderiv ℝ a x‖ ≤ 2 * ‖u x‖ * ‖fderiv ℝ u x‖ := by
    unfold a
    rw [ha.fderiv]
    have hb : ‖innerSL ℝ (u x)‖ ≤ ‖u x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
        norm_inner_le_norm (𝕜 := ℝ) (u x) z
    have hcomp := (ContinuousLinearMap.opNorm_comp_le (innerSL ℝ (u x)) (fderiv ℝ u x)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    rw [mul_assoc]
    simpa only [Nat.cast_ofNat] using
      (norm_nsmul_le (n := 2) (a := (innerSL ℝ (u x)).comp (fderiv ℝ u x))).trans
        (mul_le_mul_of_nonneg_left hcomp (by positivity))
  have aa : DifferentiableAt ℝ a x := ha.differentiableAt
  have h2 : ‖fderiv ℝ (fun y => a y * a y) x‖ ≤ 4 * ‖u x‖^3 * ‖fderiv ℝ u x‖ := by
    rw [fderiv_fun_mul aa aa]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ a x by unfold a; positivity)]
    have hh := mul_le_mul_of_nonneg_left ha' (show 0 ≤ a x by unfold a; positivity)
    unfold a at hh ⊢
    linarith
  have heq : (fun y => ((‖u y‖^4:ℝ):ℂ) * u y) = (fun y => (a y * a y) • u y) := by
    funext y
    rw [Complex.real_smul, show a y * a y = ‖u y‖^4 by unfold a; ring]
  rw [heq, fderiv_fun_smul (aa.fun_mul aa) h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    Real.norm_of_nonneg (show 0 ≤ a x * a x by exact mul_self_nonneg _)]
  have hh := mul_le_mul_of_nonneg_right h2 (norm_nonneg (u x))
  unfold a at hh ⊢
  linarith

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

lemma holder {f g h : α → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (mh : AEStronglyMeasurable h μ) (nh : ∀ x, 0 ≤ h x)
    (bound : ∀ᵐ x ∂μ, h x ≤ C * (f x ^ (4/7:ℝ) * g x ^ (3/7:ℝ))) :
    Integrable h μ ∧ (∫ x, h x ∂μ) ≤ C *
      ((∫ x, f x ∂μ) ^ (4/7:ℝ) * (∫ x, g x ∂μ) ^ (3/7:ℝ)) := by
  have conj : Real.HolderConjugate (7/4) (7/3) := by rw [Real.holderConjugate_iff]; norm_num
  have := conj.ennrealOfReal
  have F := root_mem hf nf (7/4) (by norm_num)
  have G := root_mem hg ng (7/3) (by norm_num)
  have he := integral_mul_le_Lp_mul_Lq_of_nonneg conj
    (Eventually.of_forall fun x => Real.rpow_nonneg (nf x) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (ng x) _) F G
  have hp := (F.integrable_mul G).const_mul C
  rw [show (1/(7/4):ℝ) = 4/7 by norm_num, show (1/(7/3):ℝ) = 3/7 by norm_num] at hp he
  have ih := hp.mono_nonneg mh (Eventually.of_forall nh) bound
  refine ⟨ih, (integral_mono_ae ih hp bound).trans ?_⟩
  have ef : (fun x => (f x ^ (4/7:ℝ)) ^ (7/4:ℝ)) = f := by
    funext x; rw [← Real.rpow_mul (nf x)]; norm_num
  have eg : (fun x => (g x ^ (3/7:ℝ)) ^ (7/3:ℝ)) = g := by
    funext x; rw [← Real.rpow_mul (ng x)]; norm_num
  rw [ef, eg] at he
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hc

lemma powers (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (5*x^4*y) ^ (10/7:ℝ) =
    (5:ℝ) ^ (10/7:ℝ) * ((x^10) ^ (4/7:ℝ) * (y ^ (10/3:ℝ)) ^ (3/7:ℝ)) := by
  rw [Real.mul_rpow (by positivity) hy, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul hx, ← Real.rpow_natCast_mul hx, ← Real.rpow_mul hy, mul_assoc]
  norm_num

lemma space (f : SchwartzMap Space ℂ) :
    (∫ x, ‖fderiv ℝ (fun y => ((‖f y‖^4:ℝ):ℂ) * f y) x‖ ^ (10/7:ℝ)) ≤
      (5:ℝ) ^ (10/7:ℝ) * ((∫ x, ‖f x‖^10) ^ (4/7:ℝ) *
        (∫ x, ‖fderiv ℝ f x‖ ^ (10/3:ℝ)) ^ (3/7:ℝ)) := by
  have hf : Integrable (fun x => ‖f x‖^10) := by
    simpa using (f.memLp 10 volume).integrable_norm_rpow (by norm_num) (by norm_num)
  have hg : Integrable (fun x => ‖fderiv ℝ f x‖ ^ (10/3:ℝ)) := by
    have h := ((SchwartzMap.fderivCLM ℝ Space ℂ f).memLp (ENNReal.ofReal (10/3)) volume
      ).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10/3)] at h
    exact h
  have mh := ((measurable_fderiv ℝ (fun y => ((‖f y‖^4:ℝ):ℂ) * f y)).norm.pow_const
    (10/7:ℝ)).aestronglyMeasurable (μ := volume)
  refine (holder (by positivity : 0 ≤ (5:ℝ) ^ (10/7:ℝ)) hf hg
    (fun x => by positivity) (fun x => by positivity) mh (fun x => by positivity) ?_).2
  refine Eventually.of_forall fun x => ?_
  exact (Real.rpow_le_rpow (norm_nonneg _) (gradient f x (f.differentiable x))
    (by norm_num : (0:ℝ) ≤ 10/7)).trans_eq (powers _ _ (norm_nonneg _) (norm_nonneg _))

lemma measurable_integral (u : ℝ → Space → ℂ) (hu : Continuous (Function.uncurry u)) :
    StronglyMeasurable (fun t => ∫ x, ‖fderiv ℝ
      (fun y => ((‖u t y‖^4:ℝ):ℂ) * u t y) x‖ ^ (10/7:ℝ)) := by
  let v : ℝ → Space → ℂ := fun t y => ((‖u t y‖^4:ℝ):ℂ) * u t y
  have hv : Continuous (Function.uncurry v) := by
    change Continuous (fun p => ((‖Function.uncurry u p‖^4:ℝ):ℂ) * Function.uncurry u p)
    fun_prop
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_fderiv_with_param ℝ hv).norm.pow_const (10/7:ℝ)).stronglyMeasurable

lemma prefix_measurable {l r : ℝ} (s : LocalSchwartzSolution l) (hl : 0 < l)
    (hr : r ≤ l) :
    AEStronglyMeasurable (fun t => ∫ x, ‖fderiv ℝ
      (fun y => ((‖s.u t y‖^4:ℝ):ℂ) * s.u t y) x‖ ^ (10/7:ℝ))
      (volume.restrict (Icc (-r) r)) := by
  let clamp := fun t => max (-l) (min t l)
  have he : Continuous (Function.uncurry (fun t => s.u (clamp t))) := by
    have hg : Continuous (fun p : ℝ × Space => (clamp p.1,p.2)) := by unfold clamp; fun_prop
    refine s.smooth.continuousOn.comp_continuous hg (fun p => ⟨?_,mem_univ _⟩)
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  refine (measurable_integral _ he).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have eq : clamp t = t := by
    rw [show clamp t = max (-l) (min t l) from rfl, min_eq_left (ht.2.trans hr),
      max_eq_right ((neg_le_neg hr).trans ht.1)]
  simp only [eq]

lemma finish {W X Y Z : ℝ} (hw : 0 ≤ W) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (h : W ≤ (5:ℝ) ^ (10/7:ℝ) * (X ^ (4/7:ℝ) * Y ^ (3/7:ℝ))) :
    W ^ (7/10:ℝ) ≤ 5 * (X ^ (1/10:ℝ))^4 * (Y ^ (3/10:ℝ) + Z) := by
  refine (Real.rpow_le_rpow hw h (by norm_num : (0:ℝ) ≤ 7/10)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 5), ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    ← Real.rpow_mul_natCast hx, ← mul_assoc]
  norm_num
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz) (by positivity)

end OMA.NLSQuintic

open OMA.NLSQuintic

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H1_R1.H2 := by
  refine ⟨5, by norm_num, ?_⟩
  intro l hl s X Y F r hr hg
  have sub : Icc (-r) r ⊆ Icc (-l) l :=
    Icc_subset_Icc (neg_le_neg hr.2) hr.2
  have hf := s.L10_loc.mono_set sub
  have bound := holder (by positivity : 0 ≤ (5:ℝ)^(10/7:ℝ)) hf hg
    (fun t => integral_nonneg fun x => by positivity)
    (fun t => integral_nonneg fun x => by positivity)
    (prefix_measurable s hl hr.2) (fun t => integral_nonneg fun x => by positivity)
  have step := bound (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨f,he⟩ := s.schwartz t (sub ht)
    simp only [he]
    exact space f)
  refine ⟨step.1, ?_⟩
  exact finish (integral_nonneg fun t => integral_nonneg fun x => by positivity)
    (integral_nonneg fun t => integral_nonneg fun x => by positivity)
    (integral_nonneg fun t => integral_nonneg fun x => by positivity)
    (by positivity) step.2
