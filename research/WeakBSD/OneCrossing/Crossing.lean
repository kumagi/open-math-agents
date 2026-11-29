import Mathlib

/-!
# A one-crossing criterion for Mellin moments

The strict second-moment argument applies to the rank-two example in
@travelingkitty's Left to Solve research note #523151.
-/

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology MatrixGroups

namespace BSDOneCrossing

/-- A zero-mean function that is nonpositive below a crossing and strictly
positive above it has a positive moment against any strictly increasing weight. -/
theorem positive_weighted_moment {A T : ℝ} (hT : A < T) {f w : ℝ → ℝ}
    (hw : StrictMonoOn w (Ioi A))
    (hneg : ∀ x ∈ Ioo A T, f x ≤ 0) (hpos : ∀ x > T, 0 < f x)
    (hf : IntegrableOn f (Ioi A)) (hfw : IntegrableOn (fun x => w x * f x) (Ioi A))
    (hzero : ∫ x in Ioi A, f x = 0) :
    0 < ∫ x in Ioi A, w x * f x := by
  let μ := volume.restrict (Ioi A)
  let g : ℝ → ℝ := fun x => (w x - w T) * f x
  have hg_int : Integrable g μ := by
    rw [show g = (fun x => w x * f x) - (fun x => w T * f x) by
      funext x
      exact sub_mul _ _ _]
    exact hfw.sub (hf.const_mul (w T))
  have h_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := A))] with x hx
    rcases lt_trichotomy x T with h | rfl | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hw hx hT h).le) (hneg x ⟨hx, h⟩)
    · simp [g]
    · exact (mul_pos (sub_pos.mpr (hw hT hx h)) (hpos x h)).le
  have h_support : Ioo T (T + 1) ⊆ Function.support g := by
    intro x hx
    have h := hx.1
    exact (mul_pos (sub_pos.mpr (hw hT (hT.trans h) h)) (hpos x h)).ne'
  have h_interval : 0 < μ (Ioo T (T + 1)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr]
    · rw [Real.volume_Ioo]
      simp
    · intro x hx
      exact hT.trans hx.1
  have h_integral := (integral_pos_iff_support_of_nonneg_ae h_nonneg hg_int).mpr
    (h_interval.trans_le (measure_mono h_support))
  simp_rw [g, sub_mul] at h_integral
  rwa [integral_sub hfw (hf.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
    at h_integral

/-- The increasing weight used by the second derivative at the central point. -/
theorem strictMonoOn_log_sq : StrictMonoOn (fun x : ℝ => (Real.log x)^2) (Ioi 1) := by
  intro x hx y _ hxy
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlt := Real.log_lt_log hx0 hxy
  nlinarith [mul_pos (sub_pos.mpr hlt)
    (show 0 < Real.log y + Real.log x from add_pos (hlog.trans hlt) hlog)]

/-- Differentiating twice multiplies the input by the square of the logarithm. -/
theorem mellin_hasSecond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℝ → E} {a b : ℝ} {s : ℂ} (hf : LocallyIntegrableOn f (Ioi 0))
    (htop : f =O[atTop] (fun x => x ^ (-a))) (hbot : f =O[𝓝[>] 0] (fun x => x ^ (-b)))
    (ha : s.re < a) (hb : b < s.re) :
    MellinConvergent (fun x => (Real.log x)^2 • f x) s ∧
      HasDerivAt (deriv (mellin f)) (mellin (fun x => (Real.log x)^2 • f x) s) s := by
  let g : ℝ → E := fun x => Real.log x • f x
  have he : deriv (mellin f) =ᶠ[𝓝 s] mellin g := by
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds ha,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb] with z hz_top hz_bot
    exact (mellin_hasDerivAt_of_isBigO_rpow hf htop hz_top hbot hz_bot).2.deriv
  obtain ⟨a', ha'₁, ha'₂⟩ := exists_between ha
  obtain ⟨b', hb'₁, hb'₂⟩ := exists_between hb
  have hg : LocallyIntegrableOn g (Ioi 0) :=
    hf.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx))
  have hh := mellin_hasDerivAt_of_isBigO_rpow hg
    (isBigO_rpow_top_log_smul ha'₂ htop) ha'₁
    (isBigO_rpow_zero_log_smul hb'₁ hbot) hb'₂
  constructor
  · simpa only [g, pow_two, mul_smul] using hh.1
  · simpa only [g, pow_two, mul_smul] using hh.2.congr_of_eventuallyEq he

/-- The complex-valued Mellin input for the real half-line kernel. -/
def tail (f : ℝ → ℝ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (fun x => (f x : ℂ))

theorem tail_local {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) :
    LocallyIntegrableOn (tail f) (Ioi 0) := by
  have h : IntegrableOn (fun x => (f x : ℂ)) (Ioi 1) := hf.ofReal
  exact (h.integrable_indicator measurableSet_Ioi).locallyIntegrable.locallyIntegrableOn _

theorem tail_top {f : ℝ → ℝ} {a : ℝ} (hf : f =O[atTop] (fun x => x ^ (-a))) :
    tail f =O[atTop] (fun x => x ^ (-a)) := by
  obtain ⟨c, hc⟩ := hf.isBigOWith
  refine IsBigO.of_bound c ?_
  filter_upwards [hc.bound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx1' : x ∈ Ioi (1 : ℝ) := hx1
  simpa only [tail, indicator_of_mem hx1', Complex.norm_real] using hx

theorem tail_bot (f : ℝ → ℝ) :
    tail f =O[𝓝[>] 0] (fun x => x ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with x hx
  have hx' : x < 1 := hx
  have hn : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx'.le
  simp [tail, indicator_of_notMem hn]

/-- At the centre of the Mellin transform the complex power is identically one. -/
theorem mellin_tail_one (f : ℝ → ℝ) :
    mellin (tail f) 1 = Complex.ofReal (∫ x in Ioi 1, f x) := by
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, tail]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num)), integral_complex_ofReal]

/-- Multiplication by the real log-square weight commutes with the tail extension. -/
theorem log_sq_smul_tail (f : ℝ → ℝ) :
    (fun x => (Real.log x)^2 • tail f x) = tail (fun x => (Real.log x)^2 * f x) := by
  funext x
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · simp [tail, indicator_of_mem hx, Complex.real_smul]
  · simp [tail, indicator_of_notMem hx]

theorem integrableOn_of_mellin_tail_one {f : ℝ → ℝ}
    (hf : MellinConvergent (tail f) 1) : IntegrableOn f (Ioi 1) := by
  simp only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul, tail] at hf
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))] at hf
  simpa [IntegrableOn] using hf.re

private theorem reflected_strip {a : ℝ} (ha : 1 < a) :
    ∀ᶠ z : ℂ in 𝓝 (1 : ℂ),
      (0 < z.re ∧ z.re < a) ∧ (0 < (2 - z).re ∧ (2 - z).re < a) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < a}
  have hS : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hS1 : (1 : ℂ) ∈ S := by simp [S, ha]
  have hR : Continuous (fun z : ℂ => 2 - z) := by fun_prop
  have hR1 : (1 : ℂ) ∈ (fun z : ℂ => 2 - z) ⁻¹' S := by
    simpa only [mem_preimage, show (2 : ℂ) - 1 = 1 by norm_num] using hS1
  filter_upwards [hS.mem_nhds hS1, (hS.preimage hR).mem_nhds hR1] with z hz hz'
  exact ⟨hz, hz'⟩

/-- Use the positive and negative sides of the complex functional equation
to form a completed Mellin function with centre one and even sign. -/
def symmetricTail (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  mellin (tail f) s + mellin (tail f) (2 - s)

/-- A one-crossing zero-mean tail has a symmetric Mellin transform of order
exactly two at the centre. -/
theorem symmetricTail_order_two {f : ℝ → ℝ} {T a : ℝ} (hT : 1 < T) (ha : 1 < a)
    (hneg : ∀ x ∈ Ioo 1 T, f x ≤ 0) (hpos : ∀ x > T, 0 < f x)
    (hf : IntegrableOn f (Ioi 1)) (ht : f =O[atTop] (fun x => x ^ (-a)))
    (hzero : ∫ x in Ioi 1, f x = 0) :
    symmetricTail f 1 = 0 ∧ deriv (symmetricTail f) 1 = 0 ∧
      0 < (iteratedDeriv 2 (symmetricTail f) 1).re := by
  let F := mellin (tail f)
  have hd {z : ℂ} (hz : 0 < z.re) (hza : z.re < a) :
      HasDerivAt F (deriv F z) z := by
    have h := (mellin_hasDerivAt_of_isBigO_rpow (tail_local hf) (tail_top ht)
      hza (tail_bot f) hz).2
    rw [h.deriv]
    exact h
  have hSecond := mellin_hasSecond (tail_local hf) (tail_top ht) (tail_bot f)
    (by simpa using ha : (1 : ℂ).re < a) (by norm_num : 0 < (1 : ℂ).re)
  rw [log_sq_smul_tail] at hSecond
  have hlog := integrableOn_of_mellin_tail_one hSecond.1
  have hp := positive_weighted_moment hT strictMonoOn_log_sq hneg hpos hf hlog hzero
  let m := ∫ x in Ioi 1, (Real.log x)^2 * f x
  have hdd : HasDerivAt (deriv F) (m : ℂ) 1 := by
    simpa only [F, m, mellin_tail_one] using hSecond.2
  have hder : deriv (symmetricTail f) =ᶠ[𝓝 (1 : ℂ)]
      fun z => deriv F z - deriv F (2 - z) := by
    filter_upwards [reflected_strip ha] with z ⟨hz, hz'⟩
    have H1 := hd hz.1 hz.2
    have H2 := (hd hz'.1 hz'.2).comp z ((hasDerivAt_id' z).const_sub (2 : ℂ))
    have hv := (H1.add H2).deriv
    change deriv (symmetricTail f) z = deriv F z + deriv F (2 - z) * (-1) at hv
    simpa [sub_eq_add_neg] using hv
  have hcenter : (2 : ℂ) - 1 = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [symmetricTail, hcenter, mellin_tail_one, hzero]
  · simpa [hcenter] using hder.eq_of_nhds
  · have hdd' : HasDerivAt (deriv F) (m : ℂ) (2 - 1) := by rwa [hcenter]
    have H := (hdd.sub (hdd'.comp (1 : ℂ)
      ((hasDerivAt_id' (1 : ℂ)).const_sub (2 : ℂ)))).congr_of_eventuallyEq hder
    rw [iteratedDeriv_succ, iteratedDeriv_one, H.deriv]
    simp only [mul_neg, mul_one, sub_neg_eq_add, Complex.add_re, Complex.ofReal_re]
    linarith

/-- An inversion-symmetric weight-two kernel has the symmetric tail
Mellin transform wherever both tail integrals converge. -/
theorem mellin_eq_symmetricTail {g : ℝ → ℂ} {f : ℝ → ℝ} {s : ℂ}
    (hvalue : ∀ x > 1, g x = (f x : ℂ))
    (hsym : ∀ x > 0, g x⁻¹ = (x : ℂ)^2 * g x)
    (hs : MellinConvergent (tail f) s) (hr : MellinConvergent (tail f) (2 - s)) :
    mellin g s = symmetricTail f s := by
  let u : ℝ → ℂ := fun x => (x : ℂ)^(-2 : ℂ) • tail f x⁻¹
  have hu : MellinConvergent u s := by
    dsimp only [u]
    rw [MellinConvergent.cpow_smul]
    simp_rw [← Real.rpow_neg_one]
    rw [MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    convert hr using 1
    push_cast
    ring
  have hm : mellin u s = mellin (tail f) (2 - s) := by
    dsimp only [u]
    rw [mellin_cpow_smul, mellin_comp_inv]
    congr 1
    ring
  have hsum := (hasMellin_add hs hu).2
  rw [hm] at hsum
  rw [symmetricTail, ← hsum]
  apply integral_congr_ae
  have hne : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), x ≠ 1 :=
    ae_mono Measure.restrict_le_self (ae_iff.mpr <| by
      have hx : {x : ℝ | ¬ x ≠ 1} = {1} := by ext; simp
      rw [hx, measure_singleton])
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))),
    hne] with x hx0 hneq
  change 0 < x at hx0
  change (x : ℂ)^(s - 1) • g x =
    (x : ℂ)^(s - 1) • (tail f x + u x)
  congr 1
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hnot : x ∉ Ioi (1 : ℝ) := not_lt.mpr hlt.le
    have hinv : 1 < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx0, hlt⟩
    have hmem : x⁻¹ ∈ Ioi (1 : ℝ) := hinv
    dsimp only [u]
    rw [tail, indicator_of_notMem hnot, zero_add]
    rw [indicator_of_mem hmem, ← hvalue x⁻¹ hinv, hsym x hx0]
    rw [smul_eq_mul, Complex.cpow_neg, Complex.cpow_two, inv_mul_cancel_left₀]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx0.ne')
  · have hmem : x ∈ Ioi (1 : ℝ) := hgt
    have hnot : x⁻¹ ∉ Ioi (1 : ℝ) := not_lt.mpr (inv_lt_one_of_one_lt₀ hgt).le
    dsimp only [u]
    rw [tail, indicator_of_notMem hnot, smul_zero, add_zero]
    rw [indicator_of_mem hmem, hvalue x hgt]

/-- The actual inversion-symmetric Mellin transform has the same two
vanishing derivatives and positive real second derivative. -/
theorem mellin_order_two {g : ℝ → ℂ} {f : ℝ → ℝ} {T a : ℝ} (hT : 1 < T) (ha : 1 < a)
    (hvalue : ∀ x > 1, g x = (f x : ℂ))
    (hsym : ∀ x > 0, g x⁻¹ = (x : ℂ)^2 * g x)
    (hneg : ∀ x ∈ Ioo 1 T, f x ≤ 0) (hpos : ∀ x > T, 0 < f x)
    (hf : IntegrableOn f (Ioi 1)) (ht : f =O[atTop] (fun x => x ^ (-a)))
    (hzero : ∫ x in Ioi 1, f x = 0) :
    mellin g 1 = 0 ∧ deriv (mellin g) 1 = 0 ∧
      0 < (iteratedDeriv 2 (mellin g) 1).re := by
  have hb {z : ℂ} (hz0 : 0 < z.re) (hz : z.re < a) : MellinConvergent (tail f) z :=
    mellinConvergent_of_isBigO_rpow (tail_local hf) (tail_top ht) hz (tail_bot f) hz0
  have he : mellin g =ᶠ[𝓝 (1 : ℂ)] symmetricTail f := by
    filter_upwards [reflected_strip ha] with z ⟨hz, hz'⟩
    exact mellin_eq_symmetricTail hvalue hsym (hb hz.1 hz.2) (hb hz'.1 hz'.2)
  have h := symmetricTail_order_two hT ha hneg hpos hf ht hzero
  exact ⟨he.eq_of_nhds.trans h.1, he.deriv_eq.trans h.2.1,
    by simpa only [he.iteratedDeriv_eq] using h.2.2⟩

/-- The rank-two Taylor conclusion for the uncompleted Hecke function.
The input kernel is the restriction of the cusp form to the scaled imaginary axis. -/
theorem cuspForm_L_order_two {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F : CuspForm Γ 2) {f : ℝ → ℝ} {T b : ℝ} (hT : 1 < T) (hb : 0 < b)
    (hvalue : ∀ x > 1, F (UpperHalfPlane.ofComplex (Complex.I * (b * x : ℝ))) = (f x : ℂ))
    (hsym : ∀ x > 0,
      F (UpperHalfPlane.ofComplex (Complex.I * (b * x⁻¹ : ℝ))) =
        (x : ℂ)^2 * F (UpperHalfPlane.ofComplex (Complex.I * (b * x : ℝ))))
    (hneg : ∀ x ∈ Ioo 1 T, f x ≤ 0) (hpos : ∀ x > T, 0 < f x)
    (hzero : ∫ x in Ioi 1, f x = 0) :
    (∀ j : ℕ, j < 2 → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) F) 1 = 0) ∧
      iteratedDeriv 2 (ModularForm.L (two_pos : (0 : ℤ) < 2) F) 1 ≠ 0 := by
  let g (x : ℝ) := F (UpperHalfPlane.ofComplex (Complex.I * (b * x : ℝ)))
  let Λ := ModularForm.Λ (two_pos : (0 : ℤ) < 2) F
  let P (s : ℂ) := (b : ℂ)^(-s)
  let Q (s : ℂ) := 2 / Complex.Gammaℂ s
  have he : mellin g = P * Λ := by
    funext s
    change mellin g s = (b : ℂ)^(-s) * ModularForm.Λ _ F s
    rw [CuspForm.Λ_eq_mellin]
    simpa only [g, smul_eq_mul] using
      (mellin_comp_mul_left (fun t : ℝ => (F (UpperHalfPlane.ofComplex (Complex.I * t)) : ℂ)) s hb)
  have hΛ : AnalyticAt ℂ Λ 1 := (CuspForm.differentiable_Λ _ F).analyticAt 1
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hP : AnalyticAt ℂ P 1 := ((differentiable_id.neg).const_cpow (Or.inl hb0)).analyticAt 1
  have hQ : AnalyticAt ℂ Q 1 := by
    apply Differentiable.analyticAt
    dsimp only [Q]
    simp_rw [div_eq_mul_inv]
    have hc : Differentiable ℂ (fun _ : ℂ => (2 : ℂ)) := differentiable_const _
    exact hc.mul Complex.differentiable_Gammaℂ_inv
  have hP0 : analyticOrderAt P 1 = 0 :=
    hP.analyticOrderAt_eq_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl hb0))
  have hQ0 : analyticOrderAt Q 1 = 0 :=
    hQ.analyticOrderAt_eq_zero.mpr (by simp [Q, Real.pi_ne_zero])
  let c (x : ℝ) := F (UpperHalfPlane.ofComplex (Complex.I * x))
  have hc := CuspForm.isStrongFEPair (two_pos : (0 : ℤ) < 2) F
  have hci : MellinConvergent c 1 := (hc.hasMellin 1).1
  have hgi : IntegrableOn g (Ioi 0) := by
    have h := (MellinConvergent.comp_mul_left (f := c) hb).mpr hci
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using h
  have hf : IntegrableOn f (Ioi 1) := by
    refine (hgi.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).re.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with x hx
    change (g x).re = f x
    rw [show g x = (f x : ℂ) from hvalue x hx, Complex.ofReal_re]
  have hct : c =O[atTop] (fun x => x ^ (-(2 : ℝ))) := hc.hf_top _
  have hbt : Tendsto (fun x : ℝ => b * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id
  have hgt : g =O[atTop] (fun x => x ^ (-(2 : ℝ))) := by
    have h : g =O[atTop] (fun x => b ^ (-(2 : ℝ)) * x ^ (-(2 : ℝ))) := by
      refine (hct.comp_tendsto hbt).congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact Real.mul_rpow hb.le hx.le
    exact h.of_const_mul_right
  have ht : f =O[atTop] (fun x => x ^ (-(2 : ℝ))) := by
    apply IsBigO.of_norm_left
    refine hgt.norm_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    change ‖g x‖ = ‖f x‖
    rw [show g x = (f x : ℂ) from hvalue x hx, Complex.norm_real]
  have h := mellin_order_two hT (by norm_num : (1 : ℝ) < 2)
    hvalue hsym hneg hpos hf ht hzero
  have hM : AnalyticAt ℂ (mellin g) 1 := he ▸ hP.mul hΛ
  have ho : analyticOrderAt (mellin g) 1 = (2 : ℕ) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hM).mpr
    refine ⟨?_, ?_⟩
    · intro j hj
      interval_cases j
      · simpa only [iteratedDeriv_zero] using h.1
      · simpa only [iteratedDeriv_one] using h.2.1
    · exact fun hz => by have hp := h.2.2; rw [hz, Complex.zero_re] at hp; exact lt_irrefl _ hp
  have hΛo : analyticOrderAt Λ 1 = 2 := by
    rwa [he, analyticOrderAt_mul hP hΛ, hP0, zero_add] at ho
  change (∀ j : ℕ, j < 2 → iteratedDeriv j (Λ * Q) 1 = 0) ∧
    iteratedDeriv 2 (Λ * Q) 1 ≠ 0
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hΛ.mul hQ)).mp
  rw [analyticOrderAt_mul hΛ hQ, hΛo, hQ0, add_zero]
  rfl

end BSDOneCrossing

#print axioms BSDOneCrossing.positive_weighted_moment
#print axioms BSDOneCrossing.mellin_hasSecond
#print axioms BSDOneCrossing.symmetricTail_order_two
#print axioms BSDOneCrossing.mellin_order_two
#print axioms BSDOneCrossing.cuspForm_L_order_two
