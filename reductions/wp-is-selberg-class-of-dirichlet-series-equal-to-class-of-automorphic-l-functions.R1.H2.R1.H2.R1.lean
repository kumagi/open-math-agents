import OMAReductions.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1

-- Reduction wp-is-selberg-class-of-dirichlet-series-equal-to-class-of-automorphic-l-functions.R1.H2.R1.H2.R1 of step wp-is-selberg-class-of-dirichlet-series-equal-to-class-of-automorphic-l-functions.R1.H2.R1.H2
-- Credit: @kumagi

namespace OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1_H2_R1

/-!
The prescribed unramified factors multiply as ordinary complex numbers.
We reduce to degree one and higher degree single factors. We prove
closure under Dirichlet convolution, including the divisor bound.
The local identity uses absolute convergence and the divisors of a prime
power. In particular the sibling single-factor step suffices on its own.
-/

open IsDedekindDomain NumberField Finset
open OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

/-- A single factor of degree one. -/
def H1 : Prop :=
  ∀ (φ : GLA ℚ 1 → ℂ) (ω : (Adeles ℚ)ˣ → ℂ), IsAutomorphicFactor 1 φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
        localSeries a (Ideal.absNorm v.asIdeal) s =
          localFactor 1 (Ideal.absNorm v.asIdeal) (c v) s

/-- A single factor of degree at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (φ : GLA ℚ n → ℂ) (ω : (Adeles ℚ)ˣ → ℂ), IsAutomorphicFactor n φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
        localSeries a (Ideal.absNorm v.asIdeal) s =
          localFactor n (Ideal.absNorm v.asIdeal) (c v) s

theorem norm_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  let e := Rat.ringOfIntegersEquiv.symm
  have h : (e : ℤ →+* 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) := Subsingleton.elim _ _
  have he : v.asIdeal = Ideal.map (e : ℤ →+* 𝓞 ℚ) (v.asIdeal.under ℤ) := by
    unfold Ideal.under
    rw [← h]
    exact (Ideal.map_comap_of_surjective _ e.surjective _).symm
  have eq : Ideal.absNorm (v.asIdeal.under ℤ) = Ideal.absNorm v.asIdeal :=
    Nat.card_congr (Ideal.quotientEquiv _ _ e he).toEquiv
  let _ : NeZero v.asIdeal := ⟨v.ne_bot⟩
  rw [← eq]
  exact Nat.absNorm_under_prime v.asIdeal

theorem local_summable {a : ℕ → ℂ} {p : ℕ} {s : ℂ} (hp : p.Prime)
    (ha : LSeriesSummable a s) :
    Summable (fun k : ℕ => a (p ^ k) * (p : ℂ) ^ (-((k : ℂ) * s))) := by
  unfold LSeriesSummable at ha
  refine (ha.comp_injective (Nat.pow_right_injective hp.one_lt)).congr ?_
  intro k
  simp only [Function.comp_apply, LSeries.term_of_ne_zero (pow_ne_zero k hp.ne_zero),
    Nat.cast_pow, Complex.cpow_neg, Complex.natCast_cpow_natCast_mul, div_eq_mul_inv]

theorem prime_power_coeff (a b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    LSeries.convolution a b (p ^ k) =
      ∑ ij ∈ antidiagonal k, a (p ^ ij.1) * b (p ^ ij.2) := by
  let e : ℕ ↪ ℕ := ⟨fun j => p ^ j, Nat.pow_right_injective hp.one_lt⟩
  have eq : (antidiagonal k).map (.prodMap e e) = (p ^ k).divisorsAntidiagonal := by
    refine Subset.antisymm (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k) ?_
    rintro ⟨x,y⟩ h
    have hxy : x * y = p ^ k := (Nat.mem_divisorsAntidiagonal.mp h).1
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ p ^ k from ⟨y, hxy.symm⟩)
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show y ∣ p ^ k from ⟨p ^ i, by rw [mul_comm, hxy]⟩)
    rw [← pow_add] at hxy
    exact mem_map.mpr ⟨(i,j), mem_antidiagonal.mpr (Nat.pow_right_injective hp.one_lt hxy), rfl⟩
  rw [LSeries.convolution_def]
  dsimp only
  rw [← eq, sum_map]
  rfl

theorem local_mul {a b : ℕ → ℂ} {p : ℕ} {s : ℂ} (hp : p.Prime)
    (ha : LSeriesSummable a s) (hb : LSeriesSummable b s) :
    localSeries (LSeries.convolution a b) p s = localSeries a p s * localSeries b p s := by
  unfold localSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (local_summable hp ha).norm (local_summable hp hb).norm]
  refine tsum_congr fun k => ?_
  rw [prime_power_coeff a b hp, sum_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have ij : i+j = k := mem_antidiagonal.mp hij
  subst k
  have nz : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Nat.cast_add, add_mul, neg_add, Complex.cpow_add _ _ nz]
  ring


/-- The divisor estimate follows by absorbing a bounded cost for each
prime smaller than the threshold where p^ε reaches 2. -/
theorem pairs_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisorsAntidiagonal.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^ε⁻¹)
  let d := (2:ℝ)^ε - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
  let C := max 1 d⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have hc0 : 0 ≤ C := le_trans zero_le_one hC
  have key (p j : ℕ) (hp : p.Prime) :
      (j:ℝ)+1 ≤ (if p < N then C else 1) * ((p:ℝ)^j)^ε := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (j:ℝ),
      Real.rpow_mul_natCast (by positivity)]
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have low : d ≤ (p:ℝ)^ε - 1 :=
      sub_le_sub (Real.rpow_le_rpow (by norm_num) hp2 he.le) le_rfl
    have bern := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p:ℝ)^ε - 1 by linarith) j
    rw [show 1 + ((p:ℝ)^ε-1) = (p:ℝ)^ε by ring] at bern
    split
    next =>
      have one : 1 ≤ C * ((p:ℝ)^ε-1) :=
        calc
          1 = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
          _ ≤ _ := mul_le_mul (le_max_right _ _) low hd.le hc0
      apply le_trans _ (mul_le_mul_of_nonneg_left bern hc0)
      nlinarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) j)]
    next h =>
      have h2 : (2:ℝ) ≤ (p:ℝ)^ε := by
        have hnp : (N:ℝ) ≤ p := by exact_mod_cast (le_of_not_gt h)
        exact (Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 2) he.ne').symm.le.trans
          (Real.rpow_le_rpow (by positivity) (hN.le.trans hnp) he.le)
      rw [one_mul]
      apply le_trans _ bern
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  refine ⟨C^N, fun n hn => ?_⟩
  have card : n.divisorsAntidiagonal.card ≤ n.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hx => Nat.fst_mem_divisors_of_mem_antidiagonal hx
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz (e : x = z)
      subst z
      have eq : x * y = x * w := (Nat.mem_divisorsAntidiagonal.mp hx).1.trans
        (Nat.mem_divisorsAntidiagonal.mp hz).1.symm
      have xpos : 0 < x := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
      rw [mul_left_cancel₀ xpos.ne' eq]
  have hn0 : n ≠ 0 := by omega
  refine (Nat.cast_le.mpr card).trans ?_
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  have sub : n.primeFactors.filter (· < N) ⊆ range N :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have fac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn0
  have cap : (∏ p ∈ n.primeFactors, if p < N then C else 1) ≤ C^N := by
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hC ((card_le_card sub).trans_eq (card_range N))
  refine (prod_le_prod (fun _ _ => by positivity)
    (fun p hp => key p (n.factorization p) (Nat.prime_of_mem_primeFactors hp))).trans ?_
  rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  have hfac := congrArg (fun x : ℕ => (x:ℝ)) fac
  push_cast at hfac
  rw [hfac]
  exact mul_le_mul_of_nonneg_right cap (by positivity)

theorem bound_product {G H : ℂ → ℂ} (hg : Continuous G) (hh : Continuous H)
    {A B r t : ℝ} (ga : ∀ s, ‖G s‖ ≤ A * Real.exp (‖s‖ ^ r))
    (hb : ∀ s, ‖H s‖ ≤ B * Real.exp (‖s‖ ^ t)) :
    ∃ C ρ : ℝ, ∀ s, ‖G s * H s‖ ≤ C * Real.exp (‖s‖ ^ ρ) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (f := fun z => G z * H z) (hg.mul hh).continuousOn
  let C := max M (A * B)
  refine ⟨C, max r t + 1, fun s => ?_⟩
  rcases le_total ‖s‖ 2 with h | h
  · have hm : ‖G s * H s‖ ≤ C :=
      (hM s (by simpa [Metric.mem_closedBall] using h)).trans (le_max_left _ _)
    exact hm.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hm)
      (Real.one_le_exp (by positivity)))
  · have h1 : 1 ≤ ‖s‖ := by linarith
    have hx := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left r t)
    have hy := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right r t)
    have hpow : ‖s‖ ^ r + ‖s‖ ^ t ≤ ‖s‖ ^ (max r t + 1) := by
      rw [Real.rpow_add (by linarith : 0 < ‖s‖), Real.rpow_one]
      nlinarith [Real.rpow_nonneg (norm_nonneg s) (max r t)]
    have hmul := mul_le_mul (ga s) (hb s) (norm_nonneg _) ((norm_nonneg _).trans (ga s))
    rw [mul_mul_mul_comm, ← Real.exp_add] at hmul
    have hAB : 0 ≤ A * B :=
      nonneg_of_mul_nonneg_left ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hmul)
        (Real.exp_pos _)
    rw [norm_mul]
    exact hmul.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr hpow)
      (Real.exp_pos _).le (hAB.trans (le_max_right _ _)))

theorem completed_product {k l : ℕ} {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R)
    (u : Fin k → ℝ) (v : Fin l → ℝ) (x : Fin k → ℂ) (y : Fin l → ℂ)
    (m n : ℕ) (G H : ℂ → ℂ) (s : ℂ) :
    selbergCompleted (Q*R) (Sum.elim u v ∘ finSumFinEquiv.symm)
      (Sum.elim x y ∘ finSumFinEquiv.symm) (m+n) (fun z => G z * H z) s =
    selbergCompleted Q u x m G s * selbergCompleted R v y n H s := by
  unfold selbergCompleted
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hQ.le hR.le,
    ← Fintype.prod_equiv finSumFinEquiv
      (fun i => Complex.Gamma (((Sum.elim u v i : ℝ) : ℂ) * s + Sum.elim x y i)) _
      (by intro i; simp), Fintype.prod_sum_type, pow_add, ← div_mul_div_comm]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem coeff_bound {a b : ℕ → ℂ} (ha : IsSelbergClass a)
    (hb : IsSelbergClass b) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖LSeries.convolution a b n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨A,hA⟩ := ha.2.2.2.1 (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hb.2.2.2.1 (ε/2) (by positivity)
  obtain ⟨D,hD⟩ := pairs_bound (ε/2) (by positivity)
  have ha0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 1 le_rfl)
  have hb0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 1 le_rfl)
  refine ⟨D * (A * B), fun n hn => ?_⟩
  rw [LSeries.convolution_def]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ n.divisorsAntidiagonal, (A*B) * (n : ℝ)^(ε/2) := by
      refine sum_le_sum fun ij hij => ?_
      have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hij)
      have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hij)
      rw [norm_mul]
      refine (mul_le_mul (hA _ h1) (hB _ h2) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.mul_rpow (by positivity) (by positivity),
        ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hij).1]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hD n hn) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : 0 < (n : ℝ)), add_halves]

/-- Combine the two completions and add the Euler logarithms. -/
theorem convolution_closed {a b : ℕ → ℂ} (ha : IsSelbergClass a)
    (hb : IsSelbergClass b) : IsSelbergClass (LSeries.convolution a b) := by
  refine ⟨?_, fun s hs => (ha.2.1 s hs).convolution (hb.2.1 s hs), ?_,
    coeff_bound ha hb, ?_⟩
  · simp [LSeries.convolution_def, ha.1, hb.1]
  · obtain ⟨m,G,hg,⟨A,r,ga⟩,eg,Q,k,u,x,w,hQ,hu,hx,hw,fg⟩ := ha.2.2.1
    obtain ⟨n,H,hh,⟨B,t,gb⟩,eh,R,l,v,y,z,hR,hv,hy,hz,fh⟩ := hb.2.2.1
    refine ⟨m+n, fun s => G s * H s, hg.mul hh,
      bound_product hg.continuous hh.continuous ga gb, ?_, Q*R, k+l,
      Sum.elim u v ∘ finSumFinEquiv.symm, Sum.elim x y ∘ finSumFinEquiv.symm,
      w*z, mul_pos hQ hR, ?_, ?_, ?_, ?_⟩
    · intro s hs
      dsimp only
      rw [eg s hs, eh s hs, pow_add, LSeries_convolution' (ha.2.1 s hs) (hb.2.1 s hs)]
      ring
    · intro j
      simp only [Function.comp_apply]
      cases finSumFinEquiv.symm j with
      | inl i => exact hu i
      | inr i => exact hv i
    · intro j
      simp only [Function.comp_apply]
      cases finSumFinEquiv.symm j with
      | inl i => exact hx i
      | inr i => exact hy i
    · rw [norm_mul, hw, hz, mul_one]
    · intro s hs hs'
      rw [completed_product hQ hR, completed_product hQ hR, fg s hs hs', fh s hs hs',
        map_mul]
      ring
  · obtain ⟨f,hf,⟨r,hr,A,hA⟩,ef⟩ := ha.2.2.2.2
    obtain ⟨g,hg,⟨t,ht,B,hB⟩,eg⟩ := hb.2.2.2.2
    refine ⟨f+g, ?_, ⟨max r t, max_lt hr ht, A+B, ?_⟩, ?_⟩
    · intro n hn
      simp [hf n hn, hg n hn]
    · intro n hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ha0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 1 le_rfl)
      have hb0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 1 le_rfl)
      rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        ((hA n hn).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) ha0))
        ((hB n hn).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right _ _)) hb0)))
    · intro s hs
      obtain ⟨sf, af⟩ := ef s hs
      obtain ⟨sg, bg⟩ := eg s hs
      refine ⟨sf.add sg, ?_⟩
      rw [LSeries_convolution' (ha.2.1 s hs) (hb.2.1 s hs), af, bg, LSeries_add sf sg,
        Complex.exp_add]

/-- The one-factor step in the parent implies the whole product step.
All factors keep the original exceptional set S. -/
theorem products_of_single (one : OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1.H1) :
    OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1.H2 := by
  intro m hm n φ ω ha S c he
  have assemble (t : Finset (Fin m)) (ht : t.Nonempty) :
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
        localSeries a (Ideal.absNorm v.asIdeal) s =
          ∏ i ∈ t, localFactor (n i) (Ideal.absNorm v.asIdeal) (c i v) s := by
    induction t using Finset.induction_on with
    | empty => exact (not_nonempty_empty ht).elim
    | @insert i t hi ih =>
      obtain ⟨a, hsa, fa'⟩ := one (fun _ => n i) (fun _ => φ i) (fun _ => ω i)
        (fun _ => ha i) S (fun _ => c i) (fun _ => he i)
      have fa : ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
          localSeries a (Ideal.absNorm v.asIdeal) s =
            localFactor (n i) (Ideal.absNorm v.asIdeal) (c i v) s := by
        intro v hv s hs
        simpa using fa' v hv s hs
      rcases eq_empty_or_nonempty t with rfl | hnt
      · refine ⟨a, hsa, fun v hv s hs => ?_⟩
        rw [fa v hv s hs, prod_insert hi, prod_empty, mul_one]
      · obtain ⟨b, hsb, fb⟩ := ih hnt
        refine ⟨LSeries.convolution a b, convolution_closed hsa hsb, fun v hv s hs => ?_⟩
        rw [local_mul (norm_prime v) (hsa.2.1 s hs) (hsb.2.1 s hs),
          fa v hv s hs, fb v hv s hs, prod_insert hi]
  exact assemble univ ⟨⟨0, by omega⟩, mem_univ _⟩

theorem single_of_degrees (degreeOne : H1) (higher : H2) :
    OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1.H1 := by
  intro n φ ω ha S c he
  have single : ∀ (d : ℕ) (ψ : GLA ℚ d → ℂ) (χ : (Adeles ℚ)ˣ → ℂ),
      IsAutomorphicFactor d ψ χ →
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt ψ v (c 0 v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ ∀ v, v ∉ S → ∀ s : ℂ, 1 < s.re →
        localSeries a (Ideal.absNorm v.asIdeal) s =
          localFactor d (Ideal.absNorm v.asIdeal) (c 0 v) s := by
    intro d ψ χ hψ hs
    by_cases hd : d = 1
    · subst d
      exact degreeOne ψ χ hψ S (c 0) hs
    · exact higher d (by have := hψ.1; omega) ψ χ hψ S (c 0) hs
  obtain ⟨a, hsa, fa⟩ := single (n 0) (φ 0) (ω 0) (ha 0) (he 0)
  refine ⟨a, hsa, fun v hv s hs => ?_⟩
  simpa using fa v hv s hs

theorem main : H1 → H2 → OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1.H2 :=
  fun h₁ h₂ => products_of_single (single_of_degrees h₁ h₂)

end OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1_H2_R1
