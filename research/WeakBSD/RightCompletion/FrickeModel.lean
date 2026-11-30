import RightCompletion
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-! # A Mellin model from a normalized weight-two Fricke eigenrelation -/

noncomputable section

namespace WeakBSDFrickeModel

open Filter Set MeasureTheory Asymptotics UpperHalfPlane
open scoped Topology Real MatrixGroups
open WeakBSDRightCompletion

private theorem weight_pos : (0 : ℤ) < 2 := by norm_num

/-- The restriction of the form to the positive imaginary axis. -/
def axis (f : ℍ → ℂ) (t : ℝ) : ℂ := f (ofComplex (Complex.I * t))

/-- The analytic Fricke transformation with eigenvalue w for weight two. -/
def FrickeEigen (N : ℕ) (f : ℍ → ℂ) (w : ℂ) : Prop :=
  ∀ z : ℍ, f (ofComplex (-((N : ℂ) * (z : ℂ))⁻¹)) =
    w * (N : ℂ) * (z : ℂ)^2 * f z

/-- Evaluate at height t / √N in the Mellin integral. -/
def scale (N : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹

theorem scale_pos {N : ℕ} (hN : 0 < N) : 0 < scale N :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))

theorem scale_square {N : ℕ} (hN : 0 < N) : (N : ℝ) * scale N ^ 2 = 1 := by
  unfold scale
  rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by exact_mod_cast hN.ne')]

theorem scale_cpow {N : ℕ} (hN : 0 < N) (s : ℂ) :
    (scale N : ℂ) ^ (-s) = Complex.exp (Complex.log (N : ℂ) * (s / 2)) := by
  have ha := scale_pos hN
  have hlog : Complex.log (scale N : ℂ) = -(Complex.log (N : ℂ) / 2) := by
    rw [← Complex.ofReal_log ha.le, scale, Real.log_inv, Real.log_sqrt (by positivity),
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_log (by positivity),
      Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), hlog]
  congr 1
  ring

theorem fricke_on_axis {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} {w : ℂ}
    (hw : FrickeEigen N f w) (t : ℝ) (ht : 0 < t) :
    axis f (scale N * (1 / t)) = (-w) * (t : ℂ)^2 * axis f (scale N * t) := by
  let a := scale N
  have ha : 0 < a := scale_pos hN
  have hrsq : (N : ℂ) * (a : ℂ)^2 = 1 := by exact_mod_cast scale_square hN
  have harg : -((N : ℂ) * (Complex.I * (a * t : ℝ)))⁻¹ =
      Complex.I * (a * (1 / t) : ℝ) := by
    push_cast
    have hden : (N : ℂ) * (Complex.I * ((a : ℂ) * (t : ℂ))) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hN.ne')
        (mul_ne_zero Complex.I_ne_zero
          (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr ht.ne')))
    apply (mul_right_cancel₀ hden)
    rw [neg_mul, inv_mul_cancel₀ hden]
    have hI := Complex.I_sq
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    calc
      -1 = (N : ℂ) * (a : ℂ)^2 * Complex.I^2 := by rw [hrsq, hI, one_mul]
      _ = Complex.I * ((a : ℂ) * (1 / (t : ℂ))) *
          ((N : ℂ) * (Complex.I * ((a : ℂ) * (t : ℂ)))) := by
        field_simp [ht0]
  have hnorm : (N : ℂ) * (Complex.I * (a * t : ℝ))^2 = -(t : ℂ)^2 := by
    push_cast
    calc
      _ = ((N : ℂ) * (a : ℂ)^2) * Complex.I^2 * (t : ℂ)^2 := by ring
      _ = _ := by rw [hrsq, Complex.I_sq, one_mul, neg_one_mul]
  let z := ofComplex (Complex.I * (a * t : ℝ))
  have hz : (z : ℂ) = Complex.I * (a * t : ℝ) := by
    have hp : 0 < (Complex.I * (a * t : ℝ)).im := by
      rw [Complex.I_mul_im, Complex.ofReal_re]
      exact mul_pos ha ht
    dsimp only [z]
    rw [ofComplex_apply_of_im_pos hp]
  have h := hw z
  rw [hz, harg] at h
  change f (ofComplex (Complex.I * (a * (1 / t) : ℝ))) =
    (-w) * (t : ℂ)^2 * f z
  rw [h, mul_assoc w (N : ℂ) _, hnorm]
  ring

section Cusp

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [hΓ : Γ.IsArithmetic]
  {F : Type*} [FunLike F ℍ ℂ] [hF : CuspFormClass F Γ 2]

include hF in
omit hΓ in
theorem axis_locallyIntegrable (f : F) {a : ℝ} (ha : 0 < a) :
    LocallyIntegrableOn (fun t => axis f (a * t)) (Ioi 0) := by
  have h : ContinuousOn (axis f) (Ioi 0) := by
    unfold axis
    fun_prop
  exact (h.comp (by fun_prop) (fun t ht => mul_pos ha ht)).locallyIntegrableOn
    measurableSet_Ioi

include hΓ hF in
theorem axis_decay (f : F) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (fun t => axis f (a * t)) =O[atTop] fun t : ℝ => t ^ r := by
  let Q := ModularForm.weakFEPair (Γ := Γ) weight_pos f
  have hQ : IsStrongFEPair Q := CuspForm.isStrongFEPair (Γ := Γ) weight_pos f
  have h : axis f =O[atTop] fun t : ℝ => t ^ r := by
    have hb := Q.hf_top r
    change (fun t => axis f t - Q.f₀) =O[atTop] _ at hb
    simpa only [hQ.hf₀, sub_zero] using hb
  have hcomp : Tendsto (fun t : ℝ => a * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  have h' := h.comp_tendsto hcomp
  have eq : (fun t : ℝ => (a * t) ^ r) =ᶠ[atTop] fun t => a ^ r * t ^ r := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact Real.mul_rpow ha.le ht
  exact h'.trans (eq.isBigO.trans ((isBigO_refl _ _).const_mul_left _))

include hΓ hF in
def scaledPair (f : F) {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hw0 : w ≠ 0) (hw : FrickeEigen N f w) : WeakFEPair ℂ where
  f t := axis f (scale N * t)
  g t := axis f (scale N * t)
  k := 2
  ε := -w
  f₀ := 0
  g₀ := 0
  hk := by norm_num
  hε := neg_ne_zero.mpr hw0
  hf_int := axis_locallyIntegrable (Γ := Γ) f (scale_pos hN)
  hg_int := axis_locallyIntegrable (Γ := Γ) f (scale_pos hN)
  hf_top r := by simpa using axis_decay (Γ := Γ) f (scale_pos hN) r
  hg_top r := by simpa using axis_decay (Γ := Γ) f (scale_pos hN) r
  h_feq t ht := by
    simpa [Real.rpow_two, smul_eq_mul] using fricke_on_axis hN hw t ht

theorem strong_scaledPair (f : F) {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hw0 : w ≠ 0) (hw : FrickeEigen N f w) :
    IsStrongFEPair (scaledPair (Γ := Γ) f hN hw0 hw) := ⟨rfl, rfl⟩

theorem scaledPair_completion (f : F) {N : ℕ} (hN : 0 < N) {w : ℂ}
    (hw0 : w ≠ 0) (hw : FrickeEigen N f w) :
    Set.EqOn (scaledPair (Γ := Γ) f hN hw0 hw).Λ (factor N * ModularForm.L (Γ := Γ) weight_pos f)
      {s | 0 < s.re} := by
  intro s hs
  change (scaledPair (Γ := Γ) f hN hw0 hw).Λ s = factor N s * ModularForm.L (Γ := Γ) weight_pos f s
  rw [(strong_scaledPair f hN hw0 hw).Λ_eq]
  change mellin (fun t => axis f (scale N * t)) s = _
  rw [mellin_comp_mul_left _ _ (scale_pos hN), scale_cpow hN,
    ← show ModularForm.Λ (Γ := Γ) weight_pos f = mellin (axis f) from
      CuspForm.Λ_eq_mellin (Γ := Γ) weight_pos f]
  have hΓ : Complex.Gammaℂ s ≠ 0 := by
    intro h
    exact factor_ne_zero_of_re_pos N hs (by simp [factor, h])
  dsimp only [factor, ModularForm.L, smul_eq_mul]
  field_simp

end Cusp

abbrev WeightTwoForm (N : ℕ) :=
  CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1 in
theorem matched_continuation (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : WeightTwoForm N)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hconv : ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s) :
    HasseWeil.HasAnalyticContinuation E (ModularForm.L weight_pos f) := by
  have hdiff := CuspForm.differentiable_L weight_pos f
  refine ⟨fun z => hdiff.analyticAt z, ?_⟩
  intro z hz
  exact eq_LSeries_of_summable hconv hdiff
    (fun s hs => hecke_eq_dirichlet_of_two_lt
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f _ hcoeff hs) hz


/-- Matched elliptic coefficients make the cusp form real on the positive imaginary axis. -/
theorem matched_axis_real (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : WeightTwoForm N)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (t : ℝ) (ht : 0 < t) : (axis f t).im = 0 := by
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have hperiod : (1 : ℝ) ∈ Γ.strictPeriods := by
    rw [← CongruenceSubgroup.strictWidthInfty_Gamma0 N]
    exact Γ.strictWidthInfty_mem_strictPeriods
  let z := ofComplex (Complex.I * (t : ℂ))
  have hcomplex : (z : ℂ) = Complex.I * (t : ℂ) := by
    have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
    dsimp only [z]
    rw [ofComplex_apply_of_im_pos him]
  have hparam : Function.Periodic.qParam 1 (z : ℂ) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
    rw [Function.Periodic.qParam, hcomplex, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [div_one]
    calc
      _ = 2 * (Real.pi : ℂ) * Complex.I ^ 2 * (t : ℂ) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hsum := UpperHalfPlane.hasSum_qExpansion (show (0 : ℝ) < 1 by norm_num)
    (SlashInvariantFormClass.periodic_comp_ofComplex f hperiod)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) z
  have hzero : (qExpansion 1 f).coeff 0 = 0 := by
    rw [qExpansion_coeff_zero (show (0 : ℝ) < 1 by norm_num)
      (ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num) hperiod)
      (SlashInvariantFormClass.periodic_comp_ofComplex f hperiod)]
    exact (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
  have him := Complex.hasSum_im hsum
  have allzero : (fun n : ℕ =>
      ((qExpansion 1 f).coeff n • Function.Periodic.qParam 1 (z : ℂ) ^ n).im) = 0 := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hzero]
    · rw [hcoeff n hn, hparam, smul_eq_mul]
      rw [← Complex.ofReal_pow]
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.intCast_im, mul_zero, zero_mul, add_zero,
        Pi.zero_apply]
  rw [allzero] at him
  exact him.unique hasSum_zero

theorem continuation_nontrivial (E : WeierstrassCurve.Affine ℚ) {L : ℂ → ℂ}
    (hL : HasseWeil.HasAnalyticContinuation E L)
    (hconv : ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s) :
    L ≠ 0 := by
  let c : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have hc : c 1 = 1 := by simp [c, elliptic_leading_coefficient]
  have ha : LSeries.abscissaOfAbsConv c < ⊤ :=
    (hconv 2 (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hlim : Tendsto (fun x : ℝ => LSeries c x) atTop (𝓝 1) := by
    simpa only [hc] using LSeries.tendsto_atTop ha
  intro h
  have hzero : (fun x : ℝ => LSeries c x) =ᶠ[atTop] fun _ => (0 : ℂ) := by
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    change E.LSeries (x : ℂ) = 0
    rw [← hL.2 _ (by simpa using hx), h]
    rfl
  exact one_ne_zero (tendsto_nhds_unique (hlim.congr' hzero) tendsto_const_nhds)

/-- Coefficient matching and the Fricke relation yield the corrected Mellin model. -/
def modelOfFricke (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] (f : WeightTwoForm N)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hconv : ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s)
    {w : ℂ} (hw0 : w ≠ 0) (hw : FrickeEigen N f w) : Model E := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  refine {
    conductor := N
    L := ModularForm.L weight_pos f
    pair := scaledPair f hN hw0 hw
    positiveConductor := hN
    continuation := matched_continuation E N f hcoeff hconv
    strong := strong_scaledPair f hN hw0 hw
    weightTwo := rfl
    selfDual := rfl
    rightMatch := (scaledPair_completion f hN hw0 hw).mono ?_
  }
  intro s hs
  change (3 : ℝ) / 2 < s.re at hs
  exact lt_trans (by norm_num : (0 : ℝ) < 3 / 2) hs

/-- The root number of a nontrivial self-dual model is one of the two signs. -/
theorem root_number_sign {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic]
    (M : Model E) (hnontrivial : M.L ≠ 0) : M.pair.ε = 1 ∨ M.pair.ε = -1 := by
  have he : ∃ s : ℂ, M.pair.Λ s ≠ 0 := by
    by_contra! h
    apply hnontrivial
    rw [M.reciprocal]
    ext s
    simp [h]
  obtain ⟨s, hs⟩ := he
  have first := M.reflection s
  have second := M.reflection (2 - s)
  rw [sub_sub_cancel, first] at second
  have hsq : M.pair.ε ^ 2 = 1 := by
    apply mul_right_cancel₀ hs
    rw [pow_two, mul_assoc, ← second, one_mul]
  have hz : (M.pair.ε - 1) * (M.pair.ε + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- A coefficient-matched Fricke form yields a real, nontrivial model with the stated sign. -/
theorem real_nontrivial_model (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ) [NeZero N] (f : WeightTwoForm N)
    (hcoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (hconv : ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s)
    {w : ℂ} (hw0 : w ≠ 0) (hw : FrickeEigen N f w) :
    let M := modelOfFricke E N f hcoeff hconv hw0 hw
    M.L ≠ 0 ∧ (∀ t > 0, (M.pair.f t).im = 0) ∧ M.pair.ε = -w := by
  let M := modelOfFricke E N f hcoeff hconv hw0 hw
  refine ⟨continuation_nontrivial E M.continuation hconv, ?_, rfl⟩
  intro t ht
  exact matched_axis_real E N f hcoeff (scale N * t)
    (mul_pos (scale_pos (Nat.pos_of_ne_zero (NeZero.ne N))) ht)

end WeakBSDFrickeModel

#print axioms WeakBSDFrickeModel.fricke_on_axis
#print axioms WeakBSDFrickeModel.scaledPair_completion
#print axioms WeakBSDFrickeModel.modelOfFricke
#print axioms WeakBSDFrickeModel.real_nontrivial_model
#print axioms WeakBSDFrickeModel.root_number_sign
