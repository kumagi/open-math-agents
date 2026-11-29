import Mathlib

/-!
# Flat holomorphic series from a product with vanishing integer moments

The construction uses finite sets of prime indices. The assertions below
use any sequence of integer bases at least two, which includes the primes.
-/

namespace ResurgentFlatObstruction

open Finset

def exponent (p : ℕ → ℕ) (s : Finset ℕ) : ℕ := ∏ j ∈ s, p j

noncomputable def factor (p : ℕ → ℕ) (k j : ℕ) : ℂ :=
  -((p j : ℂ)^k / (p j : ℂ)^j)

noncomputable def coefficient (p : ℕ → ℕ) (s : Finset ℕ) : ℂ :=
  ∏ j ∈ s, factor p 0 j

theorem factor_norm (p : ℕ → ℕ) (k j : ℕ) :
    ‖factor p k j‖ = (p j : ℝ)^k / (p j : ℝ)^j := by
  simp [factor]

theorem factor_summable (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (k : ℕ) :
    Summable (fun j => ‖factor p k j‖) := by
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun j => (1 / 2 : ℝ)^j * 2^k)
  · exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_right _
  · refine Filter.eventually_atTop.mpr ⟨k, ?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hp' : (2:ℝ) ≤ (p (k+i) : ℝ) := by exact_mod_cast hp (k+i)
    have hre : (p (k+i) : ℝ)^k / (p (k+i) : ℝ)^(k+i) =
        ((p (k+i) : ℝ)^i)⁻¹ := by
      rw [pow_add]
      field_simp
    rw [Real.norm_of_nonneg (norm_nonneg _), factor_norm, hre, pow_add]
    have hinv : ((p (k+i) : ℝ)^i)⁻¹ ≤ ((2:ℝ)^i)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hp' _)
    calc
      _ ≤ ((2:ℝ)^i)⁻¹ := hinv
      _ = (1/2 : ℝ)^i := by simp [one_div, inv_pow]
      _ = (1/2 : ℝ)^k * (1/2 : ℝ)^i * 2^k := by
        have hmul : (1/2 : ℝ)^k * 2^k = 1 := by rw [← mul_pow]; norm_num
        rw [mul_comm ((1/2 : ℝ)^k), mul_assoc, hmul, mul_one]

theorem coefficient_moment (p : ℕ → ℕ) (k : ℕ) (s : Finset ℕ) :
    coefficient p s * (exponent p s : ℂ)^k = ∏ j ∈ s, factor p k j := by
  unfold coefficient exponent
  push_cast
  rw [← prod_pow, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp [factor]
  ring

theorem summable_absolute_moments (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (k : ℕ) :
    Summable (fun s : Finset ℕ => ‖coefficient p s‖ * (exponent p s : ℝ)^k) := by
  apply (summable_finsetProd_of_summable_nonneg (fun j => norm_nonneg (factor p k j))
    (factor_summable p hp k)).congr
  intro s
  rw [← Complex.norm_prod, ← coefficient_moment, Complex.norm_mul, Complex.norm_pow,
    Complex.norm_natCast]

theorem vanishing_moments (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (k : ℕ) :
    ∑' s : Finset ℕ, coefficient p s * (exponent p s : ℂ)^k = 0 := by
  simp_rw [coefficient_moment]
  rw [← tprod_one_add (summable_finsetProd_of_summable_norm (factor_summable p hp k))]
  have hp' : (p k : ℂ) ≠ 0 := by exact_mod_cast (show p k ≠ 0 by have := hp k; omega)
  exact tprod_of_exists_eq_zero ⟨k, by simp [factor, pow_ne_zero _ hp']⟩

/-- A power bound for the Taylor remainder throughout the closed left half-plane. -/
theorem exp_halfplane_remainder (m : ℕ) (z : ℂ) (hz : z.re ≤ 0) :
    ‖Complex.exp z - ∑ k ∈ range m, z^k / k.factorial‖ ≤
      (Real.exp 1 + ((m : ℝ)+1)) * ‖z‖^m := by
  by_cases h : ‖z‖ ≤ 1
  · calc
      _ ≤ ‖z‖^m * Real.exp ‖z‖ := Complex.norm_exp_sub_sum_le_norm_mul_exp z m
      _ ≤ ‖z‖^m * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  · have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge h)
    have hpow : 1 ≤ ‖z‖^m := one_le_pow₀ hz1
    have hexp : ‖Complex.exp z‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr hz).trans_eq Real.exp_zero
    have hterms (k : ℕ) (hk : k ∈ range m) :
        ‖z^k / k.factorial‖ ≤ ‖z‖^m := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hfac : (1:ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      calc
        _ ≤ ‖z‖^k := div_le_self (by positivity) hfac
        _ ≤ _ := pow_le_pow_right₀ hz1 (mem_range.mp hk).le
    calc
      _ ≤ ‖Complex.exp z‖ + ‖∑ k ∈ range m, z^k / k.factorial‖ := norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ range m, ‖z^k / k.factorial‖ :=
        add_le_add hexp (norm_sum_le _ _)
      _ ≤ ‖z‖^m + ∑ _k ∈ range m, ‖z‖^m := add_le_add hpow (sum_le_sum hterms)
      _ = (((m:ℝ)+1) * ‖z‖^m) := by simp; ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 1]) (by positivity)

/-- Vanishing integer moments imply a uniform zero asymptotic expansion. -/
theorem flat_of_vanishing_moments {I : Type*} (a : I → ℂ) (n : I → ℕ)
    (habsolute : ∀ k, Summable (fun i => ‖a i‖ * (n i : ℝ)^k))
    (hvanish : ∀ k, ∑' i, a i * (n i : ℂ)^k = 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 0 →
      ‖∑' i, a i * Complex.exp ((n i : ℂ)*z)‖ ≤ C * ‖z‖^m := by
  let K := Real.exp 1 + ((m : ℝ)+1)
  let b := fun i => ‖a i‖ * (n i : ℝ)^m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb (i : I) : 0 ≤ b i := by dsimp [b]; positivity
  have hbs : Summable b := habsolute m
  refine ⟨K*(∑' i,b i), mul_nonneg hK (tsum_nonneg hb), ?_⟩
  intro z hz
  have hz' (i : I) : (((n i : ℂ)*z).re) ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (n i)) hz
  let g := fun i => a i * Complex.exp ((n i : ℂ)*z)
  let term := fun k i => a i * ((n i : ℂ)*z)^k / (k.factorial : ℂ)
  have term_eq (k : ℕ) (i : I) :
      term k i = (a i * (n i : ℂ)^k) * (z^k / (k.factorial : ℂ)) := by
    dsimp [term]
    rw [mul_pow]
    ring
  have habs (k : ℕ) : Summable (fun i => a i * (n i : ℂ)^k) :=
    (habsolute k).of_norm_bounded (fun i => by simp)
  have hterms (k : ℕ) : Summable (term k) := by
    change Summable (fun i => term k i)
    simp_rw [term_eq]
    exact (habs k).mul_right _
  have hzterm (k : ℕ) : ∑' i, term k i = 0 := by
    simp_rw [term_eq, tsum_mul_right, hvanish, zero_mul]
  have hsumAux (l : ℕ) : Summable (fun i => ∑ k ∈ range l, term k i) := by
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [sum_range_succ]
      exact ih.add (hterms l)
  have hsum := hsumAux m
  have hg : Summable g := by
    apply Summable.of_norm_bounded (g := fun i => ‖a i‖) (by simpa using habsolute 0)
    intro i
    have h : ‖Complex.exp ((n i : ℂ)*z)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr (hz' i)).trans_eq Real.exp_zero
    dsimp [g]
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left h (norm_nonneg (a i))
  have hvanishing_sum : (∑' i, ∑ k ∈ range m, term k i) = 0 := by
    rw [Summable.tsum_finsetSum (fun k _ => hterms k)]
    simp [hzterm]
  let remainder := fun i => g i - ∑ k ∈ range m, term k i
  have hrem (i : I) : ‖remainder i‖ ≤ (K*‖z‖^m)*b i := by
    have hrew : remainder i = a i *
        (Complex.exp ((n i : ℂ)*z) - ∑ k ∈ range m, ((n i : ℂ)*z)^k / (k.factorial : ℂ)) := by
      simp [remainder, g, term, mul_sub, mul_sum, mul_div_assoc]
    rw [hrew, norm_mul]
    calc
      _ ≤ ‖a i‖ * (K*‖((n i : ℂ)*z)‖^m) :=
        mul_le_mul_of_nonneg_left (exp_halfplane_remainder m _ (hz' i)) (norm_nonneg _)
      _ = _ := by simp [b, mul_pow]; ring
  have hmajor : Summable (fun i => (K*‖z‖^m)*b i) := hbs.mul_left _
  have hnorm : Summable (fun i => ‖remainder i‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hrem
  have hsum_eq : (∑' i, remainder i) = ∑' i, g i := by
    dsimp only [remainder]
    rw [hg.tsum_sub hsum, hvanishing_sum, sub_zero]
  rw [← hsum_eq]
  calc
    _ ≤ ∑' i, ‖remainder i‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, (K * ‖z‖^m)*b i := hnorm.tsum_le_tsum hrem hmajor
    _ = _ := by rw [tsum_mul_left]; ring

/-- The constructed series is flat uniformly on the whole closed left half-plane. -/
theorem uniform_flat (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 0 →
      ‖∑' s : Finset ℕ, coefficient p s * Complex.exp ((exponent p s : ℂ)*z)‖ ≤
        C * ‖z‖^m :=
  flat_of_vanishing_moments (coefficient p) (exponent p)
    (summable_absolute_moments p hp) (vanishing_moments p hp) m

/-- The flat series is nonzero even after restricting to strictly negative real inputs. -/
theorem nonzero_on_negative_reals (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) :
    ∃ x : ℝ, x < 0 ∧
      (∑' s : Finset ℕ, coefficient p s *
        Complex.exp ((exponent p s : ℂ)*(x : ℂ))) ≠ 0 := by
  classical
  have hs : Summable (fun s : Finset ℕ => ‖coefficient p s‖) := by
    simpa using summable_absolute_moments p hp 0
  let R := ∑' s : Finset ℕ, ‖coefficient p s‖
  have hR : 0 ≤ R := tsum_nonneg fun _ => norm_nonneg _
  let q := 1/(R+2)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_iff₀ (by positivity), one_mul]; linarith
  let x := Real.log q
  refine ⟨x, Real.log_neg hq0 hq1, ?_⟩
  let g := fun s : Finset ℕ => coefficient p s * Complex.exp ((exponent p s : ℂ)*(x : ℂ))
  have hnorm (s : Finset ℕ) : ‖g s‖ = ‖coefficient p s‖ * q^(exponent p s) := by
    simp [g, Complex.norm_exp, Complex.mul_re, Real.exp_nat_mul, x, Real.exp_log hq0]
  have hg : Summable g := by
    apply hs.of_norm_bounded
    intro s
    rw [hnorm]
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ hq0.le hq1.le) (norm_nonneg (coefficient p s))
  have hEmpty : g ∅ = (q:ℂ) := by
    simp [g, exponent, coefficient, ← Complex.ofReal_exp, x, Real.exp_log hq0]
  let single := fun s : Finset ℕ => if s = ∅ then (q:ℂ) else 0
  have hsingle : HasSum single (q:ℂ) := by
    exact hasSum_ite_eq _ _
  have hTail (s : Finset ℕ) : ‖g s - single s‖ ≤ ‖coefficient p s‖ * q^2 := by
    by_cases h : s = ∅
    · subst s
      simp [hEmpty, single, coefficient]
      positivity
    · have hd : 2 ≤ exponent p s := by
        obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr h
        exact (hp j).trans (single_le_prod' (fun i _ => by have := hp i; omega) hj)
      simp only [single, if_neg h, sub_zero, hnorm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le hd) (norm_nonneg _)
  have hsTail : Summable (fun s => ‖g s - single s‖) :=
    (hs.mul_right (q^2)).of_nonneg_of_le (fun _ => norm_nonneg _) hTail
  have hbound : ‖(∑' s, g s) - (q:ℂ)‖ ≤ R*q^2 := by
    rw [← hsingle.tsum_eq, ← hg.tsum_sub hsingle.summable, ← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hsTail).trans
      (hsTail.tsum_le_tsum hTail (hs.mul_right (q^2)))
  intro hzero
  change (∑' s, g s) = 0 at hzero
  rw [hzero, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] at hbound
  have hsmall : R*q < 1 := by
    dsimp [q]
    rw [mul_one_div, div_lt_iff₀ (by positivity), one_mul]
    linarith
  have hbad := mul_lt_mul_of_pos_right hsmall hq0
  nlinarith

/-- The finite products index distinct positive integers for distinct prime bases. -/
theorem exponent_injective_of_primes (p : ℕ → ℕ) (hp : ∀ j, Nat.Prime (p j))
    (hinj : Function.Injective p) : Function.Injective (exponent p) := by
  have hkey (j : ℕ) (s : Finset ℕ) : p j ∣ exponent p s ↔ j ∈ s := by
    rw [exponent, (Nat.prime_iff.mp (hp j)).dvd_finsetProd_iff]
    constructor
    · rintro ⟨i,hi,hd⟩
      have h : p j = p i := ((Nat.dvd_prime (hp i)).mp hd).resolve_left (hp j).ne_one
      exact hinj h ▸ hi
    · intro h
      exact ⟨j,h,dvd_rfl⟩
  intro s t h
  ext j
  rw [← hkey, h, hkey]

noncomputable def complexFactor (p : ℕ → ℕ) (z : ℂ) (j : ℕ) : ℂ :=
  factor p 0 j * (p j : ℂ)^(-z)

theorem complex_factor_summable (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (z : ℂ) :
    Summable (fun j => ‖complexFactor p z j‖) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (-z.re)
  refine (factor_summable p hp m).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  have hn : 0 < p j := by have := hp j; omega
  have hj : (1:ℝ) ≤ (p j : ℝ) := by exact_mod_cast (show 1 ≤ p j by have := hp j; omega)
  have hpow : (p j : ℝ)^(-z.re) ≤ (p j : ℝ)^m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hj hm
  rw [complexFactor, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re,
    factor_norm, factor_norm, pow_zero, one_div]
  exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by rw [div_eq_mul_inv, mul_comm])

private theorem exponent_cpow (p : ℕ → ℕ) (s : Finset ℕ) (z : ℂ) :
    (exponent p s : ℂ)^z = ∏ j ∈ s, (p j : ℂ)^z := by
  induction s using Finset.induction_on with
  | empty => simp [exponent]
  | @insert j s hj ih =>
    have he : exponent p (insert j s) = p j * exponent p s := by simp [exponent, hj]
    rw [he, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, prod_insert hj]

theorem dirichlet_term (p : ℕ → ℕ) (z : ℂ) (s : Finset ℕ) :
    coefficient p s * (exponent p s : ℂ)^(-z) = ∏ j ∈ s, complexFactor p z j := by
  rw [exponent_cpow, coefficient, ← prod_mul_distrib]
  rfl

theorem dirichlet_absolute (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (z : ℂ) :
    Summable (fun s : Finset ℕ => ‖coefficient p s * (exponent p s : ℂ)^(-z)‖) := by
  have hsum := summable_finsetProd_of_summable_nonneg
    (fun j => norm_nonneg (complexFactor p z j)) (complex_factor_summable p hp z)
  exact hsum.congr (fun s => by rw [dirichlet_term, Complex.norm_prod])

/-- Absolute Euler product expansion for each complex parameter. -/
theorem euler_product (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (z : ℂ) :
    ∑' s : Finset ℕ, coefficient p s * (exponent p s : ℂ)^(-z) =
      ∏' j, (1 + complexFactor p z j) := by
  simp_rw [dirichlet_term]
  exact (tprod_one_add (summable_finsetProd_of_summable_norm
    (complex_factor_summable p hp z))).symm

private theorem exponent_pos (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (s : Finset ℕ) :
    0 < exponent p s := by
  exact Finset.prod_pos fun i _ => by have := hp i; omega

/-- The Dirichlet series is holomorphic at every complex parameter. -/
theorem dirichlet_entire (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) :
    Differentiable ℂ (fun z : ℂ =>
      ∑' s : Finset ℕ, coefficient p s * (exponent p s : ℂ)^(-z)) := by
  intro z
  obtain ⟨m,hm⟩ := exists_nat_gt (-z.re)
  let U : Set ℂ := {w | -(m:ℝ) < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hz : z ∈ U := by change -(m:ℝ) < z.re; linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ =>
      ∑' s : Finset ℕ, coefficient p s * (exponent p s : ℂ)^(-z)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_absolute_moments p hp m) ?_ hU ?_
    · intro s
      have : NeZero (exponent p s : ℂ) := ⟨by exact_mod_cast (exponent_pos p hp s).ne'⟩
      have hc : Differentiable ℂ (fun _ : ℂ => coefficient p s) := differentiable_const (coefficient p s)
      have hpow : Differentiable ℂ (fun w : ℂ => (exponent p s : ℂ)^(-w)) :=
        (differentiable_const_cpow_of_neZero (exponent p s : ℂ)).comp
          differentiable_id.neg
      exact (hc.mul hpow).differentiableOn
    · intro s w hw
      change -(m:ℝ) < w.re at hw
      have hn := exponent_pos p hp s
      have hn1 : (1:ℝ) ≤ (exponent p s : ℝ) := by exact_mod_cast hn
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact hdiff.differentiableAt (hU.mem_nhds hz)

/-- The exponential series is holomorphic on the open left half-plane. -/
theorem holomorphic_series (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) :
    DifferentiableOn ℂ (fun z : ℂ =>
      ∑' s : Finset ℕ, coefficient p s * Complex.exp ((exponent p s : ℂ)*z))
      {z | z.re < 0} := by
  have hsum : Summable (fun s : Finset ℕ => ‖coefficient p s‖) := by
    simpa using summable_absolute_moments p hp 0
  refine Complex.differentiableOn_tsum_of_summable_norm hsum ?_
    (isOpen_lt Complex.continuous_re continuous_const) ?_
  · intro s
    fun_prop
  · intro s z hz
    change z.re < 0 at hz
    rw [norm_mul, Complex.norm_exp]
    have hr : ((exponent p s : ℂ)*z).re ≤ 0 := by
      simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg (α := ℝ) (exponent p s)) hz.le
    simpa using mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hr).trans_eq Real.exp_zero) (norm_nonneg (coefficient p s))

end ResurgentFlatObstruction

#print axioms ResurgentFlatObstruction.summable_absolute_moments
#print axioms ResurgentFlatObstruction.vanishing_moments
#print axioms ResurgentFlatObstruction.uniform_flat
#print axioms ResurgentFlatObstruction.nonzero_on_negative_reals
#print axioms ResurgentFlatObstruction.exponent_injective_of_primes
#print axioms ResurgentFlatObstruction.dirichlet_absolute
#print axioms ResurgentFlatObstruction.euler_product
#print axioms ResurgentFlatObstruction.dirichlet_entire
#print axioms ResurgentFlatObstruction.holomorphic_series
