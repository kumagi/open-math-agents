import OMAReductions.R_NLSCritical_NLS_apriori_R1_H1_R1
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Spatial Sobolev control for the quintic NLS bootstrap

-- Credit: @kumagi
For the CKSTT estimate (Annals of Mathematics 167, 2008), the relevant
Sobolev exponents are 30/13 and 10. To pass from compact support in
Mathlib's Gagliardo-Nirenberg-Sobolev theorem to Schwartz data, excise
small amplitudes in the target space. The truncations have a common
Lipschitz bound and are eventually the identity at each fixed value.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OMA.NLSSpatial

abbrev Space := EuclideanSpace ℝ (Fin 3)

lemma cutoff : ∃ (K : ℝ≥0) (T : ℝ → ℂ → ℂ),
    (∀ t, ContDiff ℝ 1 (T t)) ∧
    (∀ t > 0, LipschitzWith K (T t)) ∧
    (∀ t, T t =ᶠ[𝓝 0] 0) ∧
    (∀ z, Tendsto (fun t => T t z) atTop (𝓝 z)) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  let g : ℂ → ℂ := fun z => z - b z • z
  have hb : ContDiff ℝ 1 (fun z => b z • z) :=
    (b.contDiff (n := 1)).smul contDiff_id
  have hb' : HasCompactSupport (fun z => b z • z) :=
    b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hb' hb (by simp)
  have hg : ContDiff ℝ 1 g := contDiff_id.sub hb
  have hL : LipschitzWith (1+K) g := LipschitzWith.id.sub hK
  refine ⟨1+K, fun t z => t⁻¹ • g (t • z), ?_, ?_, ?_, ?_⟩
  · intro t
    change ContDiff ℝ 1 (fun z : ℂ => t⁻¹ • g (t • z))
    fun_prop
  · intro t ht
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    have hh := lipschitzWith_iff_norm_sub_le.mp hL (t • x) (t • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ t⁻¹)).trans_eq
      (by field_simp)
  · intro t
    have h : Tendsto (fun z : ℂ => t • z) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun z : ℂ => t • z) by fun_prop).tendsto 0
    filter_upwards [h.eventually (Metric.closedBall_mem_nhds 0 b.rIn_pos)] with z hz
    simp only [g, b.one_of_mem_closedBall hz, one_smul, sub_self, smul_zero, Pi.zero_apply]
  · intro z
    by_cases hz : z = 0
    · simp [hz,g]
    have hp := norm_pos_iff.mpr hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (b.rOut/‖z‖), eventually_gt_atTop (0:ℝ)] with t ht htp
    have hd : b.rOut ≤ dist (t • z) 0 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htp.le]
      exact (div_le_iff₀ hp).mp ht
    simp only [g, b.zero_of_le_dist hd, zero_smul, sub_zero, inv_smul_smul₀ htp.ne']

lemma spatial_norm :
    ∃ A : ℝ≥0, ∀ f : SchwartzMap Space ℂ,
      eLpNorm f ((10 : ℝ≥0) : ℝ≥0∞) volume ≤
        A * eLpNorm (fderiv ℝ f) ((30/13 : ℝ≥0) : ℝ≥0∞) volume := by
  obtain ⟨K,T,smooth,lip,small,lim⟩ := cutoff
  let p : ℝ≥0 := 30/13
  let q : ℝ≥0 := 10
  let C := SNormLESNormFDerivOfEqConst ℂ (volume : Measure Space) p
  refine ⟨C*K, ?_⟩
  intro f
  have hf : ContDiff ℝ 1 (⇑f) := f.smooth 1
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := ℝ))
    (f := fun t => T t ∘ f) _ (fun t => ((smooth t).comp hf).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => lim (f x))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have supp : HasCompactSupport (T t ∘ f) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    exact (small t).comp_tendsto f.tendsto_cocompact
  have hn : Module.finrank ℝ Space = 3 := by simp [Space]
  have sob := eLpNorm_le_eLpNorm_fderiv_of_eq volume ((smooth t).comp hf) supp
    (p := p) (p' := q) (by rw [← NNReal.coe_le_coe]; norm_num [p]) (by omega) (by rw [hn]; norm_num [p,q])
  have comp : ∀ x, ‖fderiv ℝ (T t ∘ f) x‖ ≤ (K:ℝ) * ‖fderiv ℝ f x‖ := by
    intro x
    rw [fderiv_comp x ((smooth t).differentiable (by norm_num) _) (hf.differentiable (by norm_num) _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (lip t ht)) (norm_nonneg _))
  have eb := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume) (Eventually.of_forall comp) (p : ℝ≥0∞)
  rw [ENNReal.ofReal_coe_nnreal] at eb
  exact sob.trans ((mul_le_mul_right eb (C : ℝ≥0∞)).trans_eq (by rw [ENNReal.coe_mul, mul_assoc]))

lemma raise_bound {X Y : ℝ} (C : ℝ≥0) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : X ^ (↑(10:ℕ) : ℝ)⁻¹ ≤ (C:ℝ) * Y ^ (30/13:ℝ)⁻¹) :
    X ≤ ((C:ℝ)+1)^10 * Y ^ (13/3:ℝ) := by
  have high := pow_le_pow_left₀ (by positivity) h 10
  rw [Real.rpow_inv_natCast_pow hx (by norm_num), mul_pow,
    ← Real.rpow_mul_natCast hy, show (30/13:ℝ)⁻¹ * ↑(10:ℕ) = 13/3 by norm_num] at high
  exact high.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ C.coe_nonneg (by linarith : (C:ℝ) ≤ (C:ℝ)+1) 10) (by positivity))

set_option maxHeartbeats 450000 in
lemma spatial_integral :
    ∃ A : ℝ, 0 < A ∧ ∀ f : SchwartzMap Space ℂ,
      (∫ x, ‖f x‖^10) ≤ A^10 * (∫ x, ‖fderiv ℝ f x‖ ^ (30/13 : ℝ)) ^ (13/3 : ℝ) := by
  obtain ⟨C,hC⟩ := spatial_norm
  refine ⟨(C:ℝ)+1, by positivity, ?_⟩
  intro f
  let p : ℝ≥0 := 30/13
  let q : ℝ≥0 := 10
  have hp : p ≠ 0 := by unfold p; positivity
  have hq : q ≠ 0 := by unfold q; positivity
  have df : MemLp (fderiv ℝ f) (p:ℝ≥0∞) volume :=
    (SchwartzMap.fderivCLM ℝ Space ℂ f).memLp _ _
  have h := hC f
  rw [(f.memLp (q:ℝ≥0∞) volume).eLpNorm_eq_integral_rpow_norm
      (by exact_mod_cast hq) ENNReal.coe_ne_top,
      df.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp) ENNReal.coe_ne_top] at h
  have ht := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, ENNReal.coe_toReal] at ht
  have eqp : (p:ℝ) = 30/13 := by norm_num [p]
  have eqq : (q:ℝ) = (↑(10:ℕ) : ℝ) := by norm_num [q]
  simp only [eqp, eqq, Real.rpow_natCast] at ht
  exact raise_bound C (by positivity) (by positivity) ht

lemma take_root {X Y Z A : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hA : 0 < A)
    (h : X ≤ A^10 * Y) :
    X^(1/10:ℝ) ≤ A * (Z + Y^(1/10:ℝ)) := by
  have e : (1/10 : ℝ) = (↑(10:ℕ) : ℝ)⁻¹ := by norm_num
  refine (Real.rpow_le_rpow hX h (by norm_num : (0:ℝ) ≤ 1/10)).trans ?_
  rw [Real.mul_rpow (by positivity) hY, e, Real.pow_rpow_inv_natCast hA.le (by norm_num)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hZ) hA.le

end OMA.NLSSpatial

open OMA.NLSSpatial

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H1_R1.H1 := by
  obtain ⟨A,hA,sp⟩ := spatial_integral
  refine ⟨A,hA,?_⟩
  intro l hl s X Y r hr hi
  have sub : Icc (-r) r ⊆ Icc (-l) l :=
    Icc_subset_Icc (neg_le_neg hr.2) hr.2
  have hX : 0 ≤ NLSCritical.L10_local r s.u := by
    unfold NLSCritical.L10_local
    exact integral_nonneg fun t => integral_nonneg fun x => by positivity
  have hY : 0 ≤ ∫ t in Icc (-r) r,
      (∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (30/13:ℝ)) ^ (13/3:ℝ) := by
    exact integral_nonneg fun t => by positivity
  have hZ : 0 ≤ (∫ t in Icc (-r) r, ∫ x, ‖fderiv ℝ (s.u t) x‖ ^ (10/3:ℝ)) ^ (3/10:ℝ) := by
    positivity
  refine take_root hX hY hZ hA ?_
  unfold NLSCritical.L10_local
  rw [← integral_const_mul]
  refine setIntegral_mono_on (s.L10_loc.mono_set sub) (hi.const_mul _) measurableSet_Icc ?_
  intro t ht
  obtain ⟨f,hf⟩ := s.schwartz t (sub ht)
  rw [hf]
  exact sp f
