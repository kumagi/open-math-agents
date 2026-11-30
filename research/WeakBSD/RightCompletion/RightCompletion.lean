import R2
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.NumberTheory.LSeries.Injectivity

/-! # A pole-safe completed L-function identity for the rational weak BSD Mellin reduction -/

noncomputable section

namespace WeakBSDRightCompletion

open Filter Set MeasureTheory
open scoped Topology BigOperators

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

/-- The conductor and archimedean factors in the unshifted weight-two normalization. -/
def factor (N : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2)

/-- This factor is entire, including at the nonpositive integers. -/
def reciprocalFactor (N : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(Complex.log (N : ℂ) * (s / 2))) * (2 * (Complex.Gammaℂ s)⁻¹)

theorem differentiable_reciprocal (N : ℕ) : Differentiable ℂ (reciprocalFactor N) := by
  unfold reciprocalFactor
  exact (by fun_prop : Differentiable ℂ (fun s : ℂ =>
    Complex.exp (-(Complex.log (N : ℂ) * (s / 2))))).mul
    ((differentiable_const (c := (2 : ℂ))).mul Complex.differentiable_Gammaℂ_inv)

theorem factor_ne_zero_of_re_pos (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    factor N s ≠ 0 := by
  unfold factor
  apply mul_ne_zero (Complex.exp_ne_zero _)
  rw [Complex.Gammaℂ_def]
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)))
      (Complex.Gamma_ne_zero_of_re_pos hs)) (by norm_num)

theorem reciprocalFactor_eq_inv (N : ℕ) (s : ℂ) :
    reciprocalFactor N s = (factor N s)⁻¹ := by
  unfold reciprocalFactor factor
  rw [Complex.exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem reciprocal_mul_factor (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    reciprocalFactor N s * factor N s = 1 := by
  rw [reciprocalFactor_eq_inv, inv_mul_cancel₀ (factor_ne_zero_of_re_pos N hs)]

/-- Match the Mellin completion on the half-plane of absolute convergence of the
elliptic Dirichlet series. -/
def RightMatch (N : ℕ) (L Λ : ℂ → ℂ) : Prop :=
  Set.EqOn Λ (factor N * L) {s | (3 : ℝ) / 2 < s.re}

theorem rightMatch_iff_reciprocal {N : ℕ} {L Λ : ℂ → ℂ}
    (hL : ∀ z, AnalyticAt ℂ L z) (hΛ : ∀ z, AnalyticAt ℂ Λ z) :
    RightMatch N L Λ ↔ L = reciprocalFactor N * Λ := by
  constructor
  · intro h
    apply AnalyticOnNhd.eq_of_eventuallyEq
      (fun z _ => hL z)
      (fun z _ => (differentiable_reciprocal N).analyticAt z |>.mul (hΛ z))
      (z₀ := (2 : ℂ))
    have hn : {s : ℂ | (3 : ℝ) / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with s hs
    have hp : 0 < s.re := lt_trans (by norm_num) hs
    have eq : Λ s = factor N s * L s := h hs
    change L s = reciprocalFactor N s * Λ s
    rw [eq, ← mul_assoc, reciprocal_mul_factor N hp, one_mul]
  · intro h s hs
    have hp : 0 < s.re := lt_trans (by norm_num) hs
    have eq : L s = reciprocalFactor N s * Λ s := congrFun h s
    change Λ s = factor N s * L s
    rw [eq, ← mul_assoc, mul_comm (factor N s) (reciprocalFactor N s),
      reciprocal_mul_factor N hp, one_mul]

theorem completion_on_positive_halfplane {N : ℕ} {L Λ : ℂ → ℂ}
    (h : L = reciprocalFactor N * Λ) :
    Set.EqOn (factor N * L) Λ {s | 0 < s.re} := by
  intro s hs
  have eq : L s = reciprocalFactor N s * Λ s := congrFun h s
  change factor N s * L s = Λ s
  rw [eq, ← mul_assoc, mul_comm (factor N s) (reciprocalFactor N s),
    reciprocal_mul_factor N hs, one_mul]

theorem central_germ {N : ℕ} {L Λ : ℂ → ℂ}
    (h : L = reciprocalFactor N * Λ) :
    factor N * L =ᶠ[𝓝 (1 : ℂ)] Λ := by
  have hn : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [hn] with s hs using completion_on_positive_halfplane h hs

theorem trivial_zero {N : ℕ} {L Λ : ℂ → ℂ}
    (h : L = reciprocalFactor N * Λ) (n : ℕ) : L (-(n : ℂ)) = 0 := by
  rw [h]
  simp [reciprocalFactor, Complex.Gammaℂ_def, Complex.Gamma_neg_nat_eq_zero]


/-- The reciprocal Gamma recurrence, including the point where the forward Gamma recurrence
requires a nonzero argument. -/
theorem gamma_reciprocal_step (s : ℂ) :
    (Complex.Gammaℂ s)⁻¹ = s * ((2 * (Real.pi : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹) := by
  by_cases hs : s = 0
  · simp [hs, Complex.Gammaℂ_def]
  · have hinv : (Complex.Gammaℂ (s + 1))⁻¹ =
        (2 * (Real.pi : ℂ)) * s⁻¹ * (Complex.Gammaℂ s)⁻¹ := by
      rw [Complex.Gammaℂ_add_one hs]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    rw [hinv]
    symm
    calc
      _ = (s * s⁻¹) * ((2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) *
          (Complex.Gammaℂ s)⁻¹ := by ring
      _ = _ := by
        have hc : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        rw [mul_inv_cancel₀ hs, inv_mul_cancel₀ hc, one_mul, one_mul]

theorem gamma_reciprocal_order_step (s : ℂ) :
    analyticOrderAt (fun z : ℂ => (Complex.Gammaℂ z)⁻¹) s =
      analyticOrderAt (id : ℂ → ℂ) s +
        analyticOrderAt (fun z : ℂ => (Complex.Gammaℂ z)⁻¹) (s + 1) := by
  let I : ℂ → ℂ := fun z => (Complex.Gammaℂ z)⁻¹
  let shift : ℂ → ℂ := fun z => z + 1
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹
  have hshift : AnalyticAt ℂ shift s := by unfold shift; fun_prop
  have hI : AnalyticAt ℂ (I ∘ shift) s :=
    (Complex.differentiable_Gammaℂ_inv.analyticAt (shift s)).comp hshift
  have hc : AnalyticAt ℂ (fun _ : ℂ => c) s := analyticAt_const
  have hc0 : c ≠ 0 :=
    inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hcOrder := hc.analyticOrderAt_eq_zero.mpr hc0
  have hderiv : deriv shift s ≠ 0 := by simp [shift]
  have hlocal := analyticOrderAt_comp_of_deriv_ne_zero (f := I) hshift hderiv
  have hrec : I = (id : ℂ → ℂ) * ((fun _ : ℂ => c) * (I ∘ shift)) :=
    funext gamma_reciprocal_step
  change analyticOrderAt I s = analyticOrderAt (id : ℂ → ℂ) s + analyticOrderAt I (shift s)
  calc
    analyticOrderAt I s =
        analyticOrderAt (id : ℂ → ℂ) s +
          (analyticOrderAt (fun _ : ℂ => c) s + analyticOrderAt (I ∘ shift) s) := by
      conv_lhs => rw [hrec]
      rw [analyticOrderAt_mul analyticAt_id (hc.mul hI), analyticOrderAt_mul hc hI]
    _ = _ := by rw [hcOrder, zero_add, hlocal]

/-- The inverse of Deligne's complex Gamma factor has a simple zero at each pole. -/
theorem gamma_reciprocal_simple (n : ℕ) :
    analyticOrderAt (fun z : ℂ => (Complex.Gammaℂ z)⁻¹) (-(n : ℂ)) = 1 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, neg_zero]
    rw [gamma_reciprocal_order_step, zero_add]
    have hid : analyticOrderAt (id : ℂ → ℂ) 0 = 1 := by simp
    have h1 : (Complex.Gammaℂ 1)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
    rw [hid, (Complex.differentiable_Gammaℂ_inv.analyticAt 1).analyticOrderAt_eq_zero.mpr h1,
      add_zero]
  | succ n ih =>
    rw [gamma_reciprocal_order_step]
    have hn : -(↑(n + 1) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have hid : analyticOrderAt (id : ℂ → ℂ) (-(↑(n + 1) : ℂ)) = 0 :=
      analyticAt_id.analyticOrderAt_eq_zero.mpr hn
    have hshift : -(↑(n + 1) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
    rw [hid, hshift, ih, zero_add]

theorem reciprocal_simple (N n : ℕ) : analyticOrderAt (reciprocalFactor N) (-(n : ℂ)) = 1 := by
  let z := -(n : ℂ)
  let e : ℂ → ℂ := fun s => Complex.exp (-(Complex.log (N : ℂ) * (s / 2)))
  have he : AnalyticAt ℂ e z := by unfold e; fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) z := analyticAt_const
  have hi := Complex.differentiable_Gammaℂ_inv.analyticAt z
  change analyticOrderAt (e * ((fun _ : ℂ => (2 : ℂ)) * fun s => (Complex.Gammaℂ s)⁻¹)) z = 1
  rw [analyticOrderAt_mul he (hc.mul hi), analyticOrderAt_mul hc hi,
    he.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _),
    hc.analyticOrderAt_eq_zero.mpr (by norm_num), zero_add, zero_add,
    gamma_reciprocal_simple]

theorem order_at_nonpositive {N : ℕ} {L Λ : ℂ → ℂ}
    (h : L = reciprocalFactor N * Λ) (n : ℕ) (hΛ : AnalyticAt ℂ Λ (-(n : ℂ))) :
    analyticOrderAt L (-(n : ℂ)) = 1 + analyticOrderAt Λ (-(n : ℂ)) := by
  rw [h, analyticOrderAt_mul ((differentiable_reciprocal N).analyticAt _) hΛ,
    reciprocal_simple]

/-- The pole-safe identity has entire models even when the globally pointwise
completion fails at the poles. The example here is an analytic test function. -/
theorem toy_model (N : ℕ) :
    RightMatch N (reciprocalFactor N) (fun _ => 1) ∧
      (fun _ : ℂ => (1 : ℂ)) ≠ factor N * reciprocalFactor N := by
  constructor
  · apply (rightMatch_iff_reciprocal
      (fun z => (differentiable_reciprocal N).analyticAt z)
      (fun _ => analyticAt_const)).mpr
    ext z
    simp
  · intro h
    have eq := congrFun h 0
    change (1 : ℂ) = factor N 0 * reciprocalFactor N 0 at eq
    simp [factor, Complex.Gammaℂ_def] at eq


open NumberField IsDedekindDomain in
theorem elliptic_leading_coefficient (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  classical
  unfold WeierstrassCurve.LFunction
  apply (ArithmeticFunction.isMultiplicative_eulerProduct _ ?_).1
  intro v
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  let localRing : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let residue : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv localRing).trans PadicInt.residueField
  unfold WeierstrassCurve.localEulerFactor
  rw [Nat.card_congr residue.toEquiv, Nat.card_zmod]
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ p.2.isPrimePow
  exact PowerSeries.constantCoeff_invOfUnit _ 1

/-- Analytic and Mellin data with matching on the Dirichlet half-plane. -/
structure Model (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] where
  conductor : ℕ
  L : ℂ → ℂ
  pair : WeakFEPair ℂ
  positiveConductor : 0 < conductor
  continuation : HasseWeil.HasAnalyticContinuation E L
  strong : IsStrongFEPair pair
  weightTwo : pair.k = 2
  selfDual : pair.g = pair.f
  rightMatch : RightMatch conductor L pair.Λ

section Central

variable {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic]

theorem Model.reciprocal (M : Model E) :
    M.L = reciprocalFactor M.conductor * M.pair.Λ :=
  (rightMatch_iff_reciprocal M.continuation.1
    (fun z => M.strong.differentiable_Λ.analyticAt z)).mp M.rightMatch

theorem Model.reflection (M : Model E) (s : ℂ) :
    M.pair.Λ (2 - s) = M.pair.ε * M.pair.Λ s := by
  have h := M.pair.functional_equation s
  rw [M.weightTwo, M.strong.symm_Λ_eq, M.selfDual, ← M.strong.Λ_eq] at h
  simpa only [Complex.ofReal_ofNat, smul_eq_mul] using h

/-- The nonpositive-integer zero is simple whenever the reflected positive value is nonzero. -/
theorem Model.simple_trivial_zero (M : Model E) (n : ℕ)
    (h : M.L (2 + (n : ℂ)) ≠ 0) : analyticOrderAt M.L (-(n : ℂ)) = 1 := by
  have hr : 0 < (2 + (n : ℂ)).re := by
    have hr' : 0 < 2 + (n : ℝ) := by positivity
    simpa using hr'
  have hL : M.pair.Λ (2 + (n : ℂ)) ≠ 0 := by
    rw [← completion_on_positive_halfplane M.reciprocal hr]
    exact mul_ne_zero (factor_ne_zero_of_re_pos M.conductor hr) h
  have hΛ : M.pair.Λ (-(n : ℂ)) ≠ 0 := by
    have eq := M.reflection (2 + (n : ℂ))
    rw [show (2 : ℂ) - (2 + (n : ℂ)) = -(n : ℂ) by ring] at eq
    rw [eq]
    exact mul_ne_zero M.pair.hε hL
  have hA := M.strong.differentiable_Λ.analyticAt (-(n : ℂ))
  rw [order_at_nonpositive M.reciprocal n hA, hA.analyticOrderAt_eq_zero.mpr hΛ, add_zero]

/-- Any nontrivial entire model of the elliptic L-series has only simple trivial zeros
at sufficiently negative integers. -/
theorem Model.eventually_simple_trivial_zeros (M : Model E) (hnontrivial : M.L ≠ 0) :
    ∀ᶠ n : ℕ in atTop, analyticOrderAt M.L (-(n : ℂ)) = 1 := by
  let a : ℕ → ℂ := ((↑) ∘ E.LFunction)
  have habs : LSeries.abscissaOfAbsConv a < ⊤ := by
    by_contra! h
    have hzero := LSeries_eq_zero_of_abscissaOfAbsConv_eq_top (top_unique h)
    apply hnontrivial
    apply AnalyticOnNhd.eq_of_eventuallyEq
      (fun z _ => M.continuation.1 z)
      (fun _ _ => analyticAt_const) (z₀ := (2 : ℂ))
    have hn : {s : ℂ | (3 : ℝ) / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with s hs
    rw [M.continuation.2 s hs]
    exact congrFun hzero s
  have ha : a 1 = 1 := by simp [a, elliptic_leading_coefficient]
  have hlim : Tendsto (fun x : ℝ => LSeries a x) atTop (𝓝 1) := by
    simpa only [ha] using LSeries.tendsto_atTop habs
  have hshift : Tendsto (fun n : ℕ => 2 + (n : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith
  filter_upwards [(hlim.comp hshift).eventually_ne one_ne_zero] with n hn
  apply M.simple_trivial_zero
  have hreal : (3 : ℝ) / 2 < 2 + (n : ℝ) := by
    have nonneg : 0 ≤ (n : ℝ) := by positivity
    linarith
  rw [M.continuation.2 _ (by simpa using hreal)]
  simpa [Function.comp_def, WeierstrassCurve.LSeries, a] using hn

theorem Model.central_order (M : Model E) :
    analyticOrderAt M.pair.Λ 1 = analyticOrderAt M.L 1 := by
  rw [analyticOrderAt_congr (central_germ M.reciprocal).symm]
  have hA : AnalyticAt ℂ (factor M.conductor) 1 :=
    ellipticCompletionFactor_analyticAt_one M.conductor
  have hN : factor M.conductor 1 ≠ 0 :=
    ellipticCompletionFactor_one_ne_zero M.conductor
  rw [analyticOrderAt_mul hA (M.continuation.1 1), hA.analyticOrderAt_eq_zero.mpr hN,
    zero_add]

theorem weakBSD_iff_completed_order (M : Model E) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      analyticOrderAt M.pair.Λ 1 = Module.finrank ℤ E.Point := by
  let r := Module.finrank ℤ E.Point
  have hLmer := M.continuation.hasMeromorphicContinuation
  have hWeak : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      meromorphicOrderAt M.L 1 = r := by
    refine ⟨?_, fun h => ⟨M.L, hLmer, h⟩⟩
    rintro ⟨L', hL', hOrder⟩
    rwa [meromorphicOrderAt_congr (hLmer.unique hL' 1)]
  rw [hWeak, (M.continuation.1 1).meromorphicOrderAt_eq, ← M.central_order]
  change (analyticOrderAt M.pair.Λ 1).map (Nat.cast : ℕ → ℤ) = ((r : ℤ) : WithTop ℤ) ↔ _
  rw [← ENat.map_natCast (Nat.cast : ℕ → ℤ) r, ENat.map_natCast_inj]

theorem root_number_of_weakBSD (M : Model E)
    (h : WeierstrassCurve.Affine.NumberField.WeakBSD E) :
    M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point := by
  have order := (weakBSD_iff_completed_order M).mp h
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (M.strong.differentiable_Λ.analyticAt 1)]
    at order
  exact (root_number_eq_sign_of_nonzero_central_derivative M.reflection order.2).symm

theorem weakBSD_iff_derivative_window (M : Model E)
    (hsign : M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      (∀ n < Module.finrank ℤ E.Point,
        (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point →
        iteratedDeriv n M.pair.Λ 1 = 0) ∧
      ∃ n ≤ Module.finrank ℤ E.Point + 1, iteratedDeriv n M.pair.Λ 1 ≠ 0 := by
  rw [weakBSD_iff_completed_order M]
  exact central_order_eq_iff_derivative_window (M.strong.differentiable_Λ.analyticAt 1)
    (fun s => by rw [M.reflection s, hsign])

/-- The parity-compatible logarithmic moments of the normalized Mellin tail. -/
def moment (M : Model E) (n : ℕ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), Real.log t ^ n • M.pair.f t

theorem compatible_derivative (M : Model E)
    (hsign : M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point) (n : ℕ)
    (hParity : (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point) :
    iteratedDeriv n M.pair.Λ 1 = 2 * moment M n := by
  have hsign' := hsign.trans hParity.symm
  rw [central_derivative_eq_tail_logMoment M.strong M.weightTwo M.selfDual, hsign', ← mul_pow]
  norm_num [moment]

theorem weakBSD_iff_moment_window (M : Model E)
    (hsign : M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      (∀ n < Module.finrank ℤ E.Point,
        (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point → moment M n = 0) ∧
      ∃ n ≤ Module.finrank ℤ E.Point + 1,
        (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point ∧ moment M n ≠ 0 := by
  rw [weakBSD_iff_derivative_window M hsign]
  have replace (n : ℕ) (hParity : (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point) :
      iteratedDeriv n M.pair.Λ 1 = 0 ↔ moment M n = 0 := by
    rw [compatible_derivative M hsign n hParity, mul_eq_zero]
    norm_num
  constructor
  · rintro ⟨hlow, n, hn, hne⟩
    have hParity := root_number_eq_sign_of_nonzero_central_derivative
      (fun s => by rw [M.reflection s, hsign]) hne
    exact ⟨fun j hj hp => (replace j hp).mp (hlow j hj hp),
      ⟨n, hn, hParity, fun h => hne ((replace n hParity).mpr h)⟩⟩
  · rintro ⟨hlow, n, hn, hParity, hne⟩
    exact ⟨fun j hj hp => (replace j hp).mpr (hlow j hj hp),
      ⟨n, hn, fun h => hne ((replace n hParity).mp h)⟩⟩

/-- R2's finite real-polynomial tail witness still supplies the upper bound
with the corrected completion hypothesis. -/
theorem weakBSD_of_polynomial_moment (M : Model E)
    (hsign : M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point)
    (hlow : ∀ n < Module.finrank ℤ E.Point,
      (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point → moment M n = 0)
    {m : ℕ} (n : Fin m → ℕ) (c : Fin m → ℝ)
    (hn : ∀ i, n i ≤ Module.finrank ℤ E.Point + 1)
    (hp : ∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point)
    (hNZ : (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (M.pair.f t).re)) ≠ 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  apply (weakBSD_iff_derivative_window M hsign).mpr
  refine ⟨?_, ?_⟩
  · intro j hj hParity
    rw [compatible_derivative M hsign j hParity, hlow j hj hParity, mul_zero]
  · apply exists_nonzero_central_derivative_of_tail_moment M.strong M.weightTwo M.selfDual
      n hn ?_ c hNZ
    intro i
    rw [hsign, hp, ← mul_pow]
    norm_num

end Central

/-- The corrected hypotheses imply the exact registered rational weak BSD proposition. -/
theorem reduction
    (models : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Nonempty (Model E))
    (parity : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : Model E),
      M.pair.ε = (-1 : ℂ) ^ Module.finrank ℤ E.Point)
    (lower : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : Model E),
      ∀ n < Module.finrank ℤ E.Point,
        (-1 : ℂ) ^ n = (-1 : ℂ) ^ Module.finrank ℤ E.Point → moment M n = 0)
    (upper : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (M : Model E),
      ∃ m : ℕ, ∃ (n : Fin m → ℕ) (c : Fin m → ℝ),
        (∀ i, n i ≤ Module.finrank ℤ E.Point + 1) ∧
        (∀ i, (-1 : ℂ) ^ n i = (-1 : ℂ) ^ Module.finrank ℤ E.Point) ∧
        (∫ t in Ioi (1 : ℝ), ∑ i, c i * (Real.log t ^ n i * (M.pair.f t).re)) ≠ 0) :
    type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro E _
  obtain ⟨M⟩ := models E
  obtain ⟨m, n, c, hn, hp, hNZ⟩ := upper E M
  exact weakBSD_of_polynomial_moment M (parity E M) (lower E M) n c hn hp hNZ

end WeakBSDRightCompletion

#print axioms WeakBSDRightCompletion.rightMatch_iff_reciprocal
#print axioms WeakBSDRightCompletion.toy_model
#print axioms WeakBSDRightCompletion.trivial_zero
#print axioms WeakBSDRightCompletion.gamma_reciprocal_simple
#print axioms WeakBSDRightCompletion.Model.simple_trivial_zero
#print axioms WeakBSDRightCompletion.Model.eventually_simple_trivial_zeros
#print axioms WeakBSDRightCompletion.root_number_of_weakBSD
#print axioms WeakBSDRightCompletion.weakBSD_iff_moment_window
#print axioms WeakBSDRightCompletion.reduction
