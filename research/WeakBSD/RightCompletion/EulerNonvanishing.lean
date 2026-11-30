import RightCompletion
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Absolute Euler products and trivial zeros -/

noncomputable section

namespace WeakBSDEuler

open Nat Filter
open scoped Topology

/-- An absolutely convergent multiplicative series cannot vanish if none of the
prime factors in its Euler product vanishes. -/
theorem tsum_ne_zero_of_prime_factors {f : ℕ → ℂ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hmul : ∀ m n, m.Coprime n → f (m * n) = f m * f n)
    (hs : Summable (fun n => ‖f n‖))
    (hnz : ∀ p : Nat.Primes, (∑' k : ℕ, f ((p : ℕ) ^ k)) ≠ 0) :
    (∑' n : ℕ, f n) ≠ 0 := by
  let tail : Nat.Primes → ℂ := fun p => ∑' k : ℕ, f ((p : ℕ) ^ (k + 1))
  let powers : Nat.Primes × ℕ → ℕ := fun t => (t.1 : ℕ) ^ (t.2 + 1)
  have hpow : Function.Injective powers := by
    rintro ⟨p, k⟩ ⟨q, m⟩ h
    obtain ⟨hp, hk⟩ := p.2.pow_inj q.2 h
    exact Prod.ext (Subtype.ext hp) hk
  have hsTail : Summable (fun p : Nat.Primes => ∑' k : ℕ, ‖f ((p : ℕ) ^ (k + 1))‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp (hs.comp_injective hpow)).2
  have ht : Summable (fun p => ‖tail p‖) :=
    hsTail.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      norm_tsum_le_tsum_norm (hs.comp_injective
        ((Nat.pow_right_injective p.2.one_lt).comp Nat.succ_injective))
  have expr (p : Nat.Primes) : (∑' k : ℕ, f ((p : ℕ) ^ k)) = 1 + tail p := by
    simpa only [pow_zero, hf1, tail] using
      (hs.comp_injective (Nat.pow_right_injective p.2.one_lt)).of_norm.tsum_eq_zero_add
  rw [← EulerProduct.eulerProduct_tprod hf1 (fun {m n} h => hmul m n h) hs hf0]
  simp only [expr]
  exact tprod_one_add_ne_zero_of_summable (fun p => by rw [← expr]; exact hnz p) ht

/-- Once its weighted coefficient sequence is summable, a quadratic reciprocal
Euler factor evaluates to the reciprocal of its polynomial. -/
theorem reciprocal_quadratic {v : ℕ → ℂ} {A B : ℂ}
    (hs : Summable v) (hzero : v 0 = 1) (hone : v 1 = A)
    (hrec : ∀ n : ℕ, v (n + 2) = A * v (n + 1) - B * v n) :
    (1 - A + B) * (∑' n : ℕ, v n) = 1 := by
  have hs₁ : Summable (fun n : ℕ => v (n + 1)) :=
    hs.comp_injective Nat.succ_injective
  have e₀ : (∑' n : ℕ, v n) = 1 + ∑' n : ℕ, v (n + 1) := by
    rw [hs.tsum_eq_zero_add, hzero]
  have e₁ : (∑' n : ℕ, v (n + 1)) = A + ∑' n : ℕ, v (n + 2) := by
    rw [hs₁.tsum_eq_zero_add]
    exact congrArg (fun c => c + ∑' n : ℕ, v (n + 2)) hone
  have e₂ : (∑' n : ℕ, v (n + 2)) =
      A * (∑' n : ℕ, v (n + 1)) - B * ∑' n : ℕ, v n := by
    conv_lhs => rw [tsum_congr hrec]
    rw [Summable.tsum_sub (hs₁.mul_left A) (hs.mul_left B),
      hs₁.tsum_mul_left, hs.tsum_mul_left]
  have er : (∑' n : ℕ, v (n + 1)) = (∑' n : ℕ, v n) - 1 := by
    rw [e₀]
    ring
  rw [er] at e₁ e₂
  linear_combination e₁ + e₂


open ArithmeticFunction in
/-- The coefficient at a power of p depends only on the power series indexed by p.
The prime-power support argument follows @perturbedmuffin's #121375 and the
parallel check by @mforgacs7. -/
theorem euler_coefficient_prime_power {ι : Type*} (index : ι ≃ Nat.Primes)
    (U : ι → PowerSeries ℤ) (hU : ∀ i, (U i).constantCoeff = 1)
    (p : Nat.Primes) (k : ℕ) :
    (eulerProduct (fun i => ofPowerSeries (index i : ℕ) (U i))) ((p : ℕ)^k) =
      PowerSeries.coeff k (U (index.symm p)) := by
  classical
  let q : ι → ℕ := fun i => (index i : ℕ)
  let localFactor : ι → ArithmeticFunction ℤ := fun i => ofPowerSeries (q i) (U i)
  let i₀ := index.symm p
  have hi₀ : q i₀ = (p : ℕ) := by simp [q, i₀]
  have hqp (i : ι) : (q i).Prime := (index i).2
  have hzero {i : ι} (hi : i ≠ i₀) {j : ℕ} (hj : 0 < j) :
      localFactor i ((p : ℕ)^j) = 0 := by
    rw [show localFactor i = ofPowerSeries (q i) (U i) from rfl,
      ofPowerSeries_apply (hqp i).one_lt, Function.extend_apply']
    · rfl
    · rintro ⟨m, hm⟩
      have hm0 : m ≠ 0 := by
        intro hm0
        rw [hm0, pow_zero] at hm
        exact (Nat.one_lt_pow hj.ne' p.2.one_lt).ne hm
      have eq := ((hqp i).pow_inj' p.2 hm0 hj.ne' hm).1
      exact hi (index.injective (Subtype.ext (eq.trans hi₀.symm)))
  have rest (T : Finset ι) (hp : i₀ ∉ T) (j : ℕ) (hj : 0 < j) :
      (∏ i ∈ T, localFactor i) ((p : ℕ)^j) = 0 := by
    induction T using Finset.induction_on generalizing j with
    | empty =>
      rw [Finset.prod_empty, one_apply_ne (Nat.one_lt_pow hj.ne' p.2.one_lt).ne']
    | insert i T hi ih =>
      rw [Finset.prod_insert hi, mul_apply]
      apply Finset.sum_eq_zero
      intro d hd
      have hd' := Nat.mem_divisorsAntidiagonal.mp hd
      obtain ⟨b, -, hb⟩ :=
        (Nat.dvd_prime_pow p.2).mp (Dvd.intro_left _ hd'.1)
      rcases Nat.eq_zero_or_pos b with rfl | hbpos
      · have hd₁ : d.1 = (p : ℕ)^j := by simpa [hb] using hd'.1
        rw [hd₁, hzero (fun h => hp (h ▸ Finset.mem_insert_self i T)) hj, zero_mul]
      · rw [hb, ih (fun h => hp (Finset.mem_insert_of_mem h)) b hbpos, mul_zero]
  have hNorth : Northcott q :=
    ⟨fun B => Set.Finite.preimage (Subtype.val_injective.comp index.injective).injOn
      (Set.finite_Iic B)⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (tendsTo_eulerProduct_ofPowerSeries q U hU ((p : ℕ)^k))
  let S := insert i₀ T
  have hS : i₀ ∈ S := Finset.mem_insert_self _ _
  have hseq := hT S (Finset.subset_insert _ _)
  change (∏ i ∈ S, localFactor i) ((p : ℕ)^k) =
    (eulerProduct (fun i => ofPowerSeries (index i : ℕ) (U i))) ((p : ℕ)^k) at hseq
  rw [← hseq, ← Finset.mul_prod_erase S localFactor hS, mul_apply]
  rw [Finset.sum_eq_single ((p : ℕ)^k, 1)]
  · have hone : (∏ i ∈ S.erase i₀, localFactor i) 1 = 1 := by
      exact (isMultiplicative_finsetProd localFactor (S.erase i₀) (fun i _ =>
        isMultiplicative_ofPowerSeries_of_isPrimePow (q i) (hqp i).isPrimePow (U i) (hU i))).1
    rw [hone, mul_one]
    dsimp only [localFactor, i₀]
    rw [show q (index.symm p) = (p : ℕ) from hi₀,
      ofPowerSeries_apply_pow p.2.one_lt]
  · intro d hd hdne
    have hd' := Nat.mem_divisorsAntidiagonal.mp hd
    obtain ⟨b, -, hb⟩ :=
      (Nat.dvd_prime_pow p.2).mp (Dvd.intro_left _ hd'.1)
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have hd₂ : d.2 = 1 := by simpa using hb
      have hd₁ : d.1 = (p : ℕ)^k := by simpa [hd₂] using hd'.1
      exact (hdne (Prod.ext hd₁ hd₂)).elim
    · rw [hb, rest _ (Finset.notMem_erase _ _) b hbpos, mul_zero]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr
      ⟨mul_one _, pow_ne_zero k p.2.ne_zero⟩)).elim


open Polynomial in
/-- Coefficients of the inverse of a normalized quadratic. This is the
formal-series recurrence from @perturbedmuffin's Dirichlet coefficient proof. -/
theorem inverse_quadratic_coefficients (a b : ℤ) :
    let P : PowerSeries ℤ := ((1 - C a * X + C b * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let U := PowerSeries.invOfUnit P 1
    PowerSeries.coeff 0 U = 1 ∧ PowerSeries.coeff 1 U = a ∧
      ∀ k : ℕ, PowerSeries.coeff (k + 2) U =
        a * PowerSeries.coeff (k + 1) U - b * PowerSeries.coeff k U := by
  intro P U
  have repr : P = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C b * PowerSeries.X ^ 2 := by
    dsimp only [P]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have constant : PowerSeries.constantCoeff P = 1 := by rw [repr]; simp
  have inverse : P * U = 1 := PowerSeries.mul_invOfUnit P 1 constant
  have h0 : PowerSeries.coeff 0 U = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit P 1
  have shift (n : ℕ) : PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * U) =
      PowerSeries.coeff n U := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have shift_one : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * U) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have h1 : PowerSeries.coeff 1 U = a := by
    have hc := congrArg (PowerSeries.coeff 1) inverse
    rw [repr, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, shift_one,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, h0, mul_one] at hc
    omega
  refine ⟨h0, h1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) inverse
  rw [repr, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, shift k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

open NumberField IsDedekindDomain Polynomial ArithmeticFunction in
theorem elliptic_prime_data (E : WeierstrassCurve ℚ) :
    E.LFunction.IsMultiplicative ∧
    ∀ p : Nat.Primes, ∃ a b : ℤ, E.LFunction (p : ℕ) = a ∧
      ∀ k : ℕ, E.LFunction ((p : ℕ) ^ (k + 2)) =
        a * E.LFunction ((p : ℕ) ^ (k + 1)) - b * E.LFunction ((p : ℕ) ^ k) := by
  classical
  let index : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  let U : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  have hexpand : E.LFunction =
      eulerProduct (fun v => ofPowerSeries (index v : ℕ) (U v)) := by
    unfold WeierstrassCurve.LFunction
    congr 1
    funext v
    let p : Nat.Primes := index v
    let _ : Fact (p : ℕ).Prime := ⟨p.2⟩
    let localRing : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    let residue : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
      (IsLocalRing.ResidueField.mapEquiv localRing).trans PadicInt.residueField
    unfold WeierstrassCurve.localEulerFactor
    rw [Nat.card_congr residue.toEquiv, Nat.card_zmod]
  have constant (v : HeightOneSpectrum (𝓞 ℚ)) : (U v).constantCoeff = 1 :=
    PowerSeries.constantCoeff_invOfUnit _ 1
  constructor
  · rw [hexpand]
    apply isMultiplicative_eulerProduct
    intro v
    exact isMultiplicative_ofPowerSeries_of_isPrimePow _ (index v).2.isPrimePow (U v) (constant v)
  · intro p
    let v := index.symm p
    let R := v.adicCompletionIntegers ℚ
    let W := E.baseChange (v.adicCompletion ℚ)
    have polynomial : ∃ a b : ℤ, W.localPolynomial R = 1 - C a * X + C b * X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      split_ifs
      · exact ⟨_, _, rfl⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨-1, 0, by simp [sub_eq_add_neg]⟩
      · exact ⟨0, 0, by simp⟩
    obtain ⟨a, b, hp⟩ := polynomial
    have val (k : ℕ) : E.LFunction ((p : ℕ)^k) = PowerSeries.coeff k (U v) := by
      rw [hexpand, euler_coefficient_prime_power index U constant]
    have coeffs := inverse_quadratic_coefficients a b
    dsimp only at coeffs
    have eq : U v = PowerSeries.invOfUnit (↑(1 - C a * X + C b * X ^ 2 : ℤ[X])) 1 := by
      change PowerSeries.invOfUnit ((W.localPolynomial R : ℤ[X]) : PowerSeries ℤ) 1 = _
      rw [hp]
    rw [← eq] at coeffs
    refine ⟨a, b, ?_, fun k => ?_⟩
    · have hval1 : E.LFunction (p : ℕ) = PowerSeries.coeff 1 (U v) := by
        simpa only [pow_one] using val 1
      exact hval1.trans coeffs.2.1
    · rw [val, val, val, coeffs.2.2]

/-- Absolute convergence of the elliptic Dirichlet series implies nonvanishing.
The local Euler sums are nonzero by the recurrence of their Euler polynomials. -/
theorem elliptic_dirichlet_ne_zero (E : WeierstrassCurve ℚ) {s : ℂ}
    (hs : LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s) : E.LSeries s ≠ 0 := by
  let f := LSeries.term (fun n : ℕ => (E.LFunction n : ℂ)) s
  have hterm {n : ℕ} (hn : n ≠ 0) : f n =
      (E.LFunction n : ℂ) * (n : ℂ) ^ (-s) := by
    dsimp only [f]
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  obtain ⟨mult, localData⟩ := elliptic_prime_data E
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by
    rw [hterm one_ne_zero]
    simp [mult.1]
  have hf : ∀ m n : ℕ, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hm
    by_cases hm0 : m = 0
    · simp [hm0, h0]
    by_cases hn0 : n = 0
    · simp [hn0, h0]
    rw [hterm (mul_ne_zero hm0 hn0), hterm hm0, hterm hn0,
      mult.2 hm, Int.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hs' : Summable (fun n => ‖f n‖) := by
    rw [summable_norm_iff]
    exact hs
  change (∑' n : ℕ, f n) ≠ 0
  apply tsum_ne_zero_of_prime_factors h0 h1 hf hs'
  intro p
  obtain ⟨a, b, hp1, hrec⟩ := localData p
  let z := (p : ℂ) ^ (-s)
  have weighted (k : ℕ) : f ((p : ℕ)^k) =
      (E.LFunction ((p : ℕ)^k) : ℂ) * z^k := by
    rw [hterm (pow_ne_zero k p.2.ne_zero), Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have eval := reciprocal_quadratic (v := fun k : ℕ => f ((p : ℕ)^k))
      (A := (a : ℂ) * z) (B := (b : ℂ) * z^2)
      ((hs'.comp_injective (Nat.pow_right_injective p.2.one_lt)).of_norm)
      (by simpa using h1) (by rw [weighted, pow_one, pow_one, hp1]) ?_
  · exact fun eq => by rw [eq, mul_zero] at eval; exact zero_ne_one eval
  · intro k
    rw [weighted, weighted, weighted, hrec, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      pow_add z k 2, pow_add z k 1, pow_one]
    ring

/-- All nonpositive-integer zeros are simple for a model with the verified
absolute convergence on the elliptic Dirichlet half-plane. -/
theorem all_trivial_zeros_simple {E : WeierstrassCurve.Affine ℚ} [E.IsElliptic]
    (M : WeakBSDRightCompletion.Model E)
    (hs : ∀ s : ℂ, 3 / 2 < s.re →
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) s)
    (n : ℕ) : analyticOrderAt M.L (-(n : ℂ)) = 1 := by
  apply M.simple_trivial_zero
  have hreal : (3 : ℝ) / 2 < 2 + (n : ℝ) := by
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  have h : (3 : ℝ) / 2 < (2 + (n : ℂ)).re := by simpa using hreal
  rw [M.continuation.2 _ h]
  exact elliptic_dirichlet_ne_zero E (hs _ h)

#print axioms WeakBSDEuler.tsum_ne_zero_of_prime_factors
#print axioms WeakBSDEuler.reciprocal_quadratic
#print axioms WeakBSDEuler.euler_coefficient_prime_power
#print axioms WeakBSDEuler.elliptic_dirichlet_ne_zero
#print axioms WeakBSDEuler.all_trivial_zeros_simple

end WeakBSDEuler
