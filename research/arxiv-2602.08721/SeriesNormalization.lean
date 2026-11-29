import OMAStatements.S_arxiv_2602_08721

/-!
# Formal normalization of the Example III WZ summand

The main results are radial_summand_scaled and coeff_summandLog.
-/

open scoped BigOperators

set_option maxHeartbeats 1000000
open Finset

noncomputable section

namespace OMA.RadialSeries

variable {ι R : Type*} [CommRing R]

def direction (i : ι) : PowerSeries (MvPolynomial ι R) :=
  PowerSeries.C (MvPolynomial.X i) * PowerSeries.X

private lemma direction_hasSubst [Finite ι] :
    MvPowerSeries.HasSubst (direction (ι := ι) (R := R)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  change (direction i : PowerSeries (MvPolynomial ι R)).constantCoeff = 0
  simp [direction]

def radial [Finite ι] : MvPowerSeries ι R →ₐ[R] PowerSeries (MvPolynomial ι R) :=
  MvPowerSeries.substAlgHom direction_hasSubst

@[simp]
theorem radial_X [Finite ι] (i : ι) :
    radial (MvPowerSeries.X i : MvPowerSeries ι R) = direction i :=
  MvPowerSeries.substAlgHom_X direction_hasSubst i

@[simp]
theorem radial_C [Finite ι] (r : R) :
    radial (MvPowerSeries.C r : MvPowerSeries ι R) = PowerSeries.C (MvPolynomial.C r) := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, PowerSeries.algebraMap_apply]
  rfl

private lemma direction_prod (α : ι →₀ ℕ) :
    (α.prod fun i k => (direction i : PowerSeries (MvPolynomial ι R)) ^ k) =
      PowerSeries.C (MvPolynomial.monomial α 1) * PowerSeries.X ^ α.degree := by
  simp only [Finsupp.prod, direction, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]
  rw [MvPolynomial.monic_monomial_eq]
  rfl

theorem coeff_radial [Finite ι] (f : MvPowerSeries ι R) (d : ℕ) (m : ι →₀ ℕ) :
    (PowerSeries.coeff d (radial f)).coeff m =
      if m.degree = d then MvPowerSeries.coeff m f else 0 := by
  classical
  unfold radial
  rw [MvPowerSeries.coe_substAlgHom]
  change ((MvPowerSeries.coeff (Finsupp.single () d))
      ((MvPowerSeries.subst direction f) : PowerSeries (MvPolynomial ι R))).coeff m = _
  rw [MvPowerSeries.coeff_subst direction_hasSubst]
  have hh := MvPowerSeries.coeff_subst_finite
    (a := direction (ι := ι) (R := R)) direction_hasSubst f (Finsupp.single () d)
  change (MvPolynomial.lcoeff R m).toAddMonoidHom
    (∑ᶠ α : ι →₀ ℕ, _) = _
  rw [(MvPolynomial.lcoeff R m).toAddMonoidHom.map_finsum hh]
  rw [finsum_eq_single _ m]
  · rw [direction_prod]
    change (MvPolynomial.coeff m) ((MvPowerSeries.coeff m f) •
      PowerSeries.coeff d (PowerSeries.C (MvPolynomial.monomial m 1) * PowerSeries.X ^ m.degree)) = _
    by_cases hm : m.degree = d
    · subst d
      simp
    · simp [hm, Ne.symm hm]
  · intro α hα
    rw [direction_prod]
    change (MvPolynomial.coeff m) ((MvPowerSeries.coeff α f) •
      PowerSeries.coeff d (PowerSeries.C (MvPolynomial.monomial α 1) * PowerSeries.X ^ α.degree)) = 0
    by_cases hm : α.degree = d
    · subst d
      simp [MvPolynomial.coeff_monomial, hα]
    · simp [Ne.symm hm]

end OMA.RadialSeries


open PowerSeries Finset.HasAntidiagonal
open scoped PowerSeries BigOperators

noncomputable section

namespace OMA.FormalExponential

variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsAddTorsionFree R]

omit [Algebra ℚ R] in
private lemma eq_of_derivative_mul {a f g : PowerSeries R}
    (h0 : f.constantCoeff = g.constantCoeff)
    (hf : d⁄dX R f = f * a) (hg : d⁄dX R g = g * a) : f = g := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      have h : coeff n (d⁄dX R f) = coeff n (d⁄dX R g) := by
        rw [hf, hg, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hsum := mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega)]
      rw [coeff_derivative, coeff_derivative] at h
      apply (smul_right_inj (Nat.succ_ne_zero n)).mp
      simpa [nsmul_eq_mul, mul_comm, Nat.cast_succ] using h

def expOf (f : PowerSeries R) : PowerSeries R := (exp R).subst f

omit [IsAddTorsionFree R] in
private lemma expOf_derivative {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    d⁄dX R (expOf f) = expOf f * d⁄dX R f := by
  rw [expOf, derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp]

omit [IsAddTorsionFree R] in
private lemma expOf_constant {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    (expOf f).constantCoeff = 1 := by
  have hf' : MvPowerSeries.constantCoeff f = 0 := hf
  change MvPowerSeries.constantCoeff ((exp R).subst f) = 1
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero' hf), finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [map_pow, hf', zero_pow hn]

lemma expOf_add {f g : PowerSeries R} (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    expOf (f + g) = expOf f * expOf g := by
  have hh : (f + g).constantCoeff = 0 := by simp [hf, hg]
  apply eq_of_derivative_mul (a := d⁄dX R (f + g))
  · simp [expOf_constant hh, expOf_constant hf, expOf_constant hg]
  · exact expOf_derivative hh
  · rw [(d⁄dX R).leibniz, smul_eq_mul, smul_eq_mul, expOf_derivative hf,
      expOf_derivative hg, map_add]
    ring

omit [IsAddTorsionFree R] in
lemma expOf_zero : expOf (0 : PowerSeries R) = 1 := by
  simp [expOf, subst_zero_eq_C_constantCoeff]

lemma expOf_neg_mul {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    expOf (-f) * expOf f = 1 := by
  rw [← expOf_add (by simp [hf]) hf, neg_add_cancel, expOf_zero]

omit [IsAddTorsionFree R] in
private lemma deriv_log_mul_add : d⁄dX R (log R) * (1 + X) = 1 := by
  rw [deriv_log, mul_add, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add, coeff_mk, coeff_succ_mul_X, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n)]
    rw [pow_succ, mul_neg_one, map_neg, neg_add_cancel]

lemma expOf_log_subst {f : PowerSeries R} (hf : f.constantCoeff = 0) :
    expOf ((log R).subst f) = 1 + f := by
  have hsub := HasSubst.of_constantCoeff_zero' hf
  have h0 : ((log R).subst f).constantCoeff = 0 := by
    exact constantCoeff_subst_eq_zero hf (log R) constantCoeff_log
  have hmult : ((d⁄dX R (log R)).subst f) * (1 + f) = 1 := by
    have he := congrArg (PowerSeries.substAlgHom hsub) (deriv_log_mul_add (R := R))
    simp only [map_mul, map_add, map_one, PowerSeries.substAlgHom_X hsub] at he
    rw [← PowerSeries.coe_substAlgHom hsub]
    exact he
  apply eq_of_derivative_mul (a := d⁄dX R ((log R).subst f))
  · simp [expOf_constant h0, hf]
  · exact expOf_derivative h0
  · rw [map_add, derivative_one, zero_add, derivative_subst hsub, ← mul_assoc,
      mul_comm (1 + f), hmult, one_mul]

end OMA.FormalExponential


namespace OMA.FormalExponential

open PowerSeries
open scoped PowerSeries BigOperators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def harmonicScalar (j n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℚ) ^ j)⁻¹)

def logCoefficient (j : ℕ) : ℚ :=
  if j = 0 then 0 else (-1 : ℚ) ^ (j + 1) / j

def risingLog (z : R) (n : ℕ) : PowerSeries R :=
  ∑ k ∈ Finset.range n,
    rescale (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * z) (log R)

def risingNormalized (z : R) (n : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range n,
    (1 + (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * z) • (X : PowerSeries R))

theorem coeff_risingLog (z : R) (n j : ℕ) :
    coeff j (risingLog z n) =
      algebraMap ℚ R (logCoefficient j * harmonicScalar j n) * z ^ j := by
  rw [risingLog, map_sum, harmonicScalar, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have h : coeff j (log R) = algebraMap ℚ R (logCoefficient j) := by
    by_cases hj : j = 0 <;> simp [coeff_log, logCoefficient, hj]
  rw [coeff_rescale, h, mul_pow, ← map_pow, inv_pow]
  ring

theorem risingLog_constant (z : R) (n : ℕ) :
    (risingLog z n).constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_risingLog]
  simp [logCoefficient]

section TorsionFree

variable [IsAddTorsionFree R]

theorem expOf_finset_sum {I : Type*} (s : Finset I) (p : I → PowerSeries R)
    (hp : ∀ i ∈ s, (p i).constantCoeff = 0) :
    expOf (∑ i ∈ s, p i) = ∏ i ∈ s, expOf (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expOf_zero]
  | @insert i s hi ih =>
    have hi0 := hp i (Finset.mem_insert_self i s)
    have hs0 : ∀ j ∈ s, (p j).constantCoeff = 0 :=
      fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have hs : PowerSeries.constantCoeff (∑ j ∈ s, p j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero hs0
    rw [Finset.sum_insert hi, Finset.prod_insert hi, expOf_add hi0 hs, ih hs0]

theorem expOf_risingLog (z : R) (n : ℕ) : expOf (risingLog z n) = risingNormalized z n := by
  rw [risingLog, risingNormalized, expOf_finset_sum]
  · apply Finset.prod_congr rfl
    intro k _
    rw [rescale_eq_subst, expOf_log_subst]
    simp
  · intro k _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp [coeff_log]

end TorsionFree

end OMA.FormalExponential


namespace OMA.FormalExponential

open PowerSeries
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma normalize_linearFactor (z : R) (k : ℕ) :
    (1 + z • (X : PowerSeries R)) + (k : PowerSeries R) =
      ((k + 1 : ℕ) : PowerSeries R) *
        (1 + (algebraMap ℚ R (((k + 1 : ℕ) : ℚ)⁻¹) * z) • X) := by
  let r : ℚ := ((k + 1 : ℕ) : ℚ)
  let v : R := algebraMap ℚ R r⁻¹ * z
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast Nat.succ_ne_zero k
  have hcast : algebraMap ℚ R r = ((k + 1 : ℕ) : R) := by simp [r]
  have hz : ((k + 1 : ℕ) : R) * v = z := by
    dsimp only [v]
    rw [← hcast, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul]
  change (1 + z • (X : PowerSeries R)) + (k : PowerSeries R) =
    ((k + 1 : ℕ) : PowerSeries R) * (1 + v • X)
  have hmul : ((k + 1 : ℕ) : PowerSeries R) * C v = C z := by
    rw [← map_natCast (PowerSeries.C (R := R)) (k + 1), ← map_mul, hz]
  rw [mul_add, mul_one, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc,
    hmul, Nat.cast_add, Nat.cast_one]
  abel

theorem rising_eval_normalized (z : R) (m : ℕ) :
    (ascPochhammer (PowerSeries R) m).eval (1 + z • X) =
      (m.factorial : PowerSeries R) * risingNormalized z m := by
  induction m with
  | zero => simp [risingNormalized]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, normalize_linearFactor, Nat.factorial_succ, Nat.cast_mul]
    simp only [risingNormalized, Finset.prod_range_succ]
    ring

theorem risingNormalized_constant (z : R) (m : ℕ) :
    (risingNormalized z m).constantCoeff = 1 := by
  simp [risingNormalized, map_prod, constantCoeff_smul]

end OMA.FormalExponential


namespace OMA.S_arxiv_2602_08721

open OMA.RadialSeries OMA.FormalExponential
open scoped BigOperators

abbrev ParameterPolynomial := MvPolynomial (Fin 5) ℚ
abbrev Radial := PowerSeries ParameterPolynomial

private lemma radial_elementary (k : ℕ) :
    radial (elementary k) =
      PowerSeries.C (MvPolynomial.esymm (Fin 5) ℚ k) * PowerSeries.X ^ k := by
  rw [elementary, MvPolynomial.esymm, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_prod]
  have hk := (Finset.mem_powersetCard.mp hs).2
  simp only [radial_X, direction, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, hk]

def numeratorSlope (ij : Fin 5 × Fin 5) : ParameterPolynomial :=
  MvPolynomial.C (1/2) * MvPolynomial.esymm (Fin 5) ℚ 1 -
    MvPolynomial.X ij.1 - MvPolynomial.X ij.2

private lemma radial_numerator_argument (ij : Fin 5 × Fin 5) :
    radial (1 + MvPowerSeries.C (1/2 : ℚ) * elementary 1 -
      MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) =
      1 + numeratorSlope ij • (PowerSeries.X : Radial) := by
  simp only [map_sub, map_add, map_one, map_mul, radial_C, radial_X, radial_elementary,
    direction, numeratorSlope, PowerSeries.smul_eq_C_mul, pow_one]
  ring

private lemma radial_denominator_argument (i : Fin 5) :
    radial (1 + (MvPowerSeries.X i : ParamSeries)) =
      1 + (MvPolynomial.X i : ParameterPolynomial) • (PowerSeries.X : Radial) := by
  rw [map_add, map_one, radial_X]
  simp only [direction, PowerSeries.smul_eq_C_mul]

private lemma radial_rising (z : ParamSeries) (a : ParameterPolynomial) (m : ℕ)
    (h : radial z = 1 + a • (PowerSeries.X : Radial)) :
    radial (rising z m) = (m.factorial : Radial) * risingNormalized a m := by
  let φ : ℚ →+* Radial := radial.toRingHom.comp MvPowerSeries.C
  have hφ : φ = algebraMap ℚ Radial := by
    apply RingHom.ext
    intro q
    exact radial.commutes q
  change radial.toRingHom (Polynomial.eval₂ MvPowerSeries.C z (ascPochhammer ℚ m)) = _
  rw [Polynomial.hom_eval₂]
  change Polynomial.eval₂ φ (radial z) (ascPochhammer ℚ m) = _
  rw [hφ, ← ascPochhammer_eval₂, h, rising_eval_normalized]

private lemma constantCoeff_rising (z : ParamSeries) (m : ℕ)
    (h : MvPowerSeries.constantCoeff z = 1) :
    MvPowerSeries.constantCoeff (rising z m) = (m.factorial : ℚ) := by
  have hc : MvPowerSeries.constantCoeff.comp (MvPowerSeries.C (σ := Fin 5)) = RingHom.id ℚ := by
    apply RingHom.ext
    intro r
    simp
  rw [rising, Polynomial.hom_eval₂, hc, h, Polynomial.eval₂_id, ascPochhammer_eval_one]

end OMA.S_arxiv_2602_08721


namespace OMA.S_arxiv_2602_08721

open OMA.RadialSeries OMA.FormalExponential
open scoped BigOperators

private noncomputable def numerator (n : ℕ) : ParamSeries :=
  ∏ ij ∈ pairs, rising (1 + MvPowerSeries.C (1/2 : ℚ) * elementary 1 -
    MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1)

private noncomputable def denominator (n : ℕ) : ParamSeries :=
  ∏ i : Fin 5, rising (1 + MvPowerSeries.X i) (2 * n)

noncomputable def numeratorLog (n : ℕ) : Radial :=
  ∑ ij ∈ pairs, risingLog (numeratorSlope ij) (n - 1)

noncomputable def denominatorLog (n : ℕ) : Radial :=
  ∑ i : Fin 5, risingLog (MvPolynomial.X i) (2 * n)

noncomputable def summandLog (n : ℕ) : Radial := numeratorLog n - denominatorLog n

private lemma numeratorLog_constant (n : ℕ) : (numeratorLog n).constantCoeff = 0 := by
  simp [numeratorLog, map_sum, risingLog_constant]

private lemma denominatorLog_constant (n : ℕ) : (denominatorLog n).constantCoeff = 0 := by
  simp [denominatorLog, map_sum, risingLog_constant]

private lemma radial_numerator (n : ℕ) :
    radial (numerator n) = ((n - 1).factorial : Radial) ^ 10 * expOf (numeratorLog n) := by
  have h (ij : Fin 5 × Fin 5) :
      radial (rising (1 + MvPowerSeries.C (1/2 : ℚ) * elementary 1 -
        MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) (n - 1)) =
        ((n - 1).factorial : Radial) * risingNormalized (numeratorSlope ij) (n - 1) :=
    radial_rising _ _ _ (radial_numerator_argument ij)
  unfold numerator
  rw [map_prod]
  simp_rw [h, ← expOf_risingLog]
  rw [Finset.prod_mul_distrib, Finset.prod_const, show pairs.card = 10 by decide +kernel]
  unfold numeratorLog
  rw [expOf_finset_sum _ _ (fun ij _ => risingLog_constant _ _)]

private lemma radial_denominator (n : ℕ) :
    radial (denominator n) = ((2 * n).factorial : Radial) ^ 5 * expOf (denominatorLog n) := by
  have h (i : Fin 5) :
      radial (rising (1 + MvPowerSeries.X i) (2 * n)) =
        ((2 * n).factorial : Radial) * risingNormalized (MvPolynomial.X i) (2 * n) :=
    radial_rising _ _ _ (radial_denominator_argument i)
  unfold denominator
  rw [map_prod]
  simp_rw [h, ← expOf_risingLog]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold denominatorLog
  rw [expOf_finset_sum _ _ (fun i _ => risingLog_constant _ _)]

private lemma summand_mul_denominator (n : ℕ) :
    summand n * denominator n = (-1 : ParamSeries) ^ (n - 1) *
      factorPolynomial n * numerator n := by
  have h0 : MvPowerSeries.constantCoeff (denominator n) ≠ 0 := by
    unfold denominator
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [constantCoeff_rising _ _ (by simp)]
    exact_mod_cast Nat.factorial_ne_zero (2 * n)
  change ((-1 : ParamSeries) ^ (n - 1) * factorPolynomial n * numerator n *
    (denominator n)⁻¹) * denominator n = _
  rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ h0, mul_one]

/-- Removes the parameter-free signs and factorials from the Example III summand. -/
theorem radial_summand_scaled (n : ℕ) :
    radial (summand n) * ((2 * n).factorial : Radial) ^ 5 =
      (-1 : Radial) ^ (n - 1) * ((n - 1).factorial : Radial) ^ 10 *
        radial (factorPolynomial n) * expOf (summandLog n) := by
  let numScale := ((n - 1).factorial : Radial) ^ 10
  let denScale := ((2 * n).factorial : Radial) ^ 5
  let sign := (-1 : Radial) ^ (n - 1)
  have hcross : radial (summand n) * (denScale * expOf (denominatorLog n)) =
      sign * numScale * radial (factorPolynomial n) * expOf (numeratorLog n) := by
    rw [show denScale * expOf (denominatorLog n) = radial (denominator n) from
      (radial_denominator n).symm, ← map_mul, summand_mul_denominator]
    simp only [map_mul, map_pow, map_neg, map_one, radial_numerator, sign, numScale]
    ring
  have hlog : expOf (numeratorLog n) * expOf (-denominatorLog n) = expOf (summandLog n) := by
    rw [summandLog, sub_eq_add_neg,
      expOf_add (numeratorLog_constant n) (by simp [denominatorLog_constant])]
  change radial (summand n) * denScale =
    sign * numScale * radial (factorPolynomial n) * expOf (summandLog n)
  calc
    radial (summand n) * denScale =
        (radial (summand n) * (denScale * expOf (denominatorLog n))) *
          expOf (-denominatorLog n) := by
      rw [mul_assoc, mul_assoc, mul_comm (expOf (denominatorLog n)),
        expOf_neg_mul (denominatorLog_constant n), mul_one]
    _ = _ := by rw [hcross, mul_assoc, hlog]

theorem coeff_summandLog (n j : ℕ) :
    PowerSeries.coeff j (summandLog n) =
      algebraMap ℚ ParameterPolynomial (logCoefficient j * harmonicScalar j (n - 1)) *
        (∑ ij ∈ pairs, numeratorSlope ij ^ j) -
      algebraMap ℚ ParameterPolynomial (logCoefficient j * harmonicScalar j (2 * n)) *
        MvPolynomial.psum (Fin 5) ℚ j := by
  simp [summandLog, numeratorLog, denominatorLog, map_sum, coeff_risingLog,
    MvPolynomial.psum, Finset.mul_sum]

end OMA.S_arxiv_2602_08721
