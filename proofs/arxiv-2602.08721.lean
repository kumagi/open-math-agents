import OMAStatements.S_arxiv_2602_08721

/-!
# Lean proof of Au's Example III Hilbert-series conjecture

The proof identifies the coefficient span before summation in every degree.
The lower bound uses symbolic harmonic coordinates and the rank of a
coefficient matrix. The upper bound uses permutation symmetry.

The conclusion is OMA.S_arxiv_2602_08721.proof_of_conjecture.
-/

noncomputable section

section HarmonicSequenceAux

/-!
# Algebraic independence of two families of harmonic sequences

For each finite set of positive orders, the sequences H_(n-1)^(j) and H_(2n)^(j)
are jointly algebraically independent over Q(n), interpreted as germs at infinity.
The final theorem is OMA.WZHarmonic.harmonic_independent.

This supplies the algebraic-independence argument for Au's Example III
(arXiv:2602.08721, Conjecture 3.5). The proof uses the rational telescoping
criterion of Schneider (arXiv:0808.2596, Theorem 6.1) and proves it here with
minimal leading monomials and partial derivatives. Sums of Laurent coefficients
over integer-translation classes rule out a rational telescoping relation.
-/

open MvPolynomial MonomialOrder
open scoped MonomialOrder BigOperators


namespace OMA.AffineDifference

variable {ι K : Type*} [Field K]

def affineShift (σ : K →+* K) (increments : ι → K) :
    MvPolynomial ι K →+* MvPolynomial ι K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ)
    (fun i => MvPolynomial.X i + MvPolynomial.C (increments i))

private lemma affineShift_monomial (m : MonomialOrder ι) (σ : K →+* K)
    (increments : ι → K) (d : ι →₀ ℕ) {c : K} (hc : c ≠ 0) :
    m.degree (affineShift σ increments (monomial d c)) = d ∧
      m.leadingCoeff (affineShift σ increments (monomial d c)) = σ c := by
  classical
  let v (i : ι) : MvPolynomial ι K := X i + C (increments i)
  have hlt (i : ι) : m.degree (C (increments i) : MvPolynomial ι K) ≺[m]
      m.degree (X i : MvPolynomial ι K) := by
    rw [m.degree_C, m.degree_X, map_zero, toSyn_lt_iff_ne_zero]
    simp
  have hd (i : ι) : m.degree (v i) = Finsupp.single i 1 := by
    change m.degree (X i + C (increments i)) = _
    rw [m.degree_add_of_lt (hlt i), m.degree_X]
  have hm (i : ι) : m.Monic (v i) := by
    change m.leadingCoeff (X i + C (increments i)) = 1
    rw [m.leadingCoeff_add_of_lt (hlt i), m.leadingCoeff_X]
  let prod := ∏ i ∈ d.support, v i ^ d i
  have hpmonic : m.Monic prod := MonomialOrder.Monic.prod (fun i _ => (hm i).pow)
  have hpdeg : m.degree prod = d := by
    change m.degree (∏ i ∈ d.support, v i ^ d i) = d
    rw [m.degree_prod]
    · simp only [MonomialOrder.degree_pow, hd]
      exact (Finset.sum_congr rfl (fun i _ => by ext j; simp [Finsupp.single_apply]))
        |>.trans (Finsupp.sum_single d)
    · intro i _
      exact ((hm i).pow : m.Monic (v i ^ d i)).ne_zero
  have hh : affineShift σ increments (monomial d c) = C (σ c) * prod := by
    rw [MvPolynomial.monomial_eq]
    simp only [affineShift, map_mul, Finsupp.prod, map_prod, map_pow,
      eval₂Hom_C, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, prod, v]
  have hc' : (C (σ c) : MvPolynomial ι K) ≠ 0 := by
    intro he
    apply hc
    apply σ.injective
    rw [map_zero]
    exact (C_injective ι K) (by simpa using he)
  rw [hh, m.degree_mul hc' hpmonic.ne_zero, m.degree_C, zero_add, hpdeg,
    m.leadingCoeff_mul, m.leadingCoeff_C, hpmonic.leadingCoeff_eq_one, mul_one]
  exact ⟨rfl, rfl⟩

theorem affineShift_leading (m : MonomialOrder ι) (σ : K →+* K)
    (increments : ι → K) (p : MvPolynomial ι K) :
    m.degree (affineShift σ increments p) = m.degree p ∧
      m.leadingCoeff (affineShift σ increments p) = σ (m.leadingCoeff p) := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  let T := affineShift σ increments
  let D := m.degree p
  have hd : D ∈ p.support := m.degree_mem_support hp
  have hD : p.coeff D ≠ 0 := mem_support_iff.mp hd
  have hrepr : T p = ∑ b ∈ p.support, T (monomial b (p.coeff b)) := by
    rw [← map_sum]
    congr 1
    exact MvPolynomial.as_sum p
  have hbound : m.degree (T p) ≼[m] D := by
    rw [hrepr]
    refine m.degree_sum_le.trans (Finset.sup_le ?_)
    intro b hb
    rw [(affineShift_monomial m σ increments b (mem_support_iff.mp hb)).1]
    exact m.le_degree hb
  have hcoeff : (T p).coeff D = σ (p.coeff D) := by
    rw [hrepr, coeff_sum, Finset.sum_eq_single D]
    · have ht := affineShift_monomial m σ increments D hD
      simpa [T, MonomialOrder.leadingCoeff, ht.1] using ht.2
    · intro b hb hneq
      apply m.coeff_eq_zero_of_lt
      rw [(affineShift_monomial m σ increments b (mem_support_iff.mp hb)).1]
      exact lt_of_le_of_ne (m.le_degree hb) (fun he => hneq (m.toSyn.injective he))
    · intro he
      exact (he hd).elim
  have hreverse : D ≼[m] m.degree (T p) := by
    apply m.le_degree
    rw [mem_support_iff, hcoeff]
    exact fun h => hD (σ.injective (h.trans (map_zero σ).symm))
  have heq : m.degree (T p) = D := m.toSyn.injective (le_antisymm hbound hreverse)
  refine ⟨heq, ?_⟩
  change m.leadingCoeff (T p) = _
  rw [MonomialOrder.leadingCoeff, heq]
  exact hcoeff

theorem pderiv_affineShift (σ : K →+* K) (increments : ι → K)
    (i : ι) (p : MvPolynomial ι K) :
    pderiv i (affineShift σ increments p) = affineShift σ increments (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [affineShift]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    have hx : affineShift σ increments (X j) = X j + C (increments j) := by
      simp [affineShift]
    have hdx : affineShift σ increments (pderiv i (X j)) = pderiv i (X j) := by
      by_cases h : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne h]
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp, hx, hdx]
    simp [map_add]

end OMA.AffineDifference

namespace OMA.AffineDifference

open MvPolynomial MonomialOrder
open scoped MonomialOrder BigOperators

variable {ι K A : Type*} [Field K] [CommRing A]

theorem invariant_of_relation (m : MonomialOrder ι)
    (σ : K →+* K) (τ : A →+* A) (emb : K →+* A)
    (inc : ι → K) (seq : ι → A)
    (hemb : Function.Injective emb)
    (hσ : ∀ k, τ (emb k) = emb (σ k))
    (hseq : ∀ i, τ (seq i) = seq i + emb (inc i))
    (hrel : ∃ p : MvPolynomial ι K, p ≠ 0 ∧ eval₂Hom emb seq p = 0) :
    ∃ p : MvPolynomial ι K, 0 < p.totalDegree ∧ affineShift σ inc p = p := by
  classical
  let T := affineShift σ inc
  let E := eval₂Hom emb seq
  have hcom : E.comp T = τ.comp E := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [E, T, affineShift] using (hσ c).symm
    · intro i
      simpa [E, T, affineShift] using (hseq i).symm
  have eval_const (k : K) : E (C k) = emb k := eval₂Hom_C emb seq _
  let order (p q : MvPolynomial ι K) := m.degree p ≺[m] m.degree q
  have hwf : WellFounded order :=
    InvImage.wf (fun p => m.toSyn (m.degree p)) m.wellFoundedLT_syn.wf
  let candidates := {p : MvPolynomial ι K | p ≠ 0 ∧ E p = 0}
  obtain ⟨p, hp, hmin⟩ := hwf.has_min candidates hrel
  have hp0 : p ≠ 0 := hp.1
  have hpE : E p = 0 := hp.2
  let c := m.leadingCoeff p
  have hc : c ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hp0
  let q := C c⁻¹ * p
  have hc' : (C c⁻¹ : MvPolynomial ι K) ≠ 0 := by simp [hc]
  have hq0 : q ≠ 0 := mul_ne_zero hc' hp0
  have hqE : E q = 0 := by simp [q, hpE]
  have hqdeg : m.degree q = m.degree p := by
    dsimp only [q]
    rw [m.degree_mul hc' hp0, m.degree_C, zero_add]
  have hqtop : m.leadingCoeff q = 1 := by
    dsimp only [q]
    rw [m.leadingCoeff_mul, m.leadingCoeff_C]
    exact inv_mul_cancel₀ hc
  have hpos : 0 < q.totalDegree := by
    by_contra! h
    have he : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hu : emb (q.coeff 0) = 0 := by
      rw [← eval_const, ← he, hqE]
    have hu' : q.coeff 0 = 0 := hemb (by simpa using hu)
    exact hq0 (by rw [he, hu', map_zero])
  refine ⟨q, hpos, sub_eq_zero.mp ?_⟩
  by_contra hd0
  have hdeg : m.degree (T q) = m.degree q :=
    (affineShift_leading m σ inc q).1
  have htop : m.leadingCoeff (T q) = 1 := by
    change m.leadingCoeff (affineShift σ inc q) = _
    rw [(affineShift_leading m σ inc q).2, hqtop, map_one]
  have hdiff : E (T q - q) = 0 := by
    have he := RingHom.congr_fun hcom q
    change E (T q) = τ (E q) at he
    rw [map_sub, he, hqE, map_zero, sub_zero]
  have hle : m.degree (T q - q) ≼[m] m.degree q := by
    apply m.degree_sub_le.trans
    rw [hdeg, sup_idem]
  have hlt : m.degree (T q - q) ≺[m] m.degree q := by
    apply lt_of_le_of_ne hle
    intro hh
    have heq := m.toSyn.injective hh
    have hnon := m.coeff_degree_ne_zero_iff.mpr hd0
    rw [heq, coeff_sub, ← hdeg] at hnon
    change m.leadingCoeff (T q) - (q.coeff (m.degree (T q))) ≠ 0 at hnon
    rw [hdeg, show q.coeff (m.degree q) = 1 from hqtop, htop, sub_self] at hnon
    exact hnon rfl
  have hrel' : T q - q ∈ candidates := ⟨hd0, hdiff⟩
  apply (hmin (T q - q) hrel')
  change m.degree (T q - q) ≺[m] m.degree p
  simpa only [hqdeg] using hlt

end OMA.AffineDifference

namespace OMA.AffineDifference

open MvPolynomial MonomialOrder
open scoped MonomialOrder BigOperators

variable {ι K A : Type*} [Field K] [CommRing A]

private lemma partial_reduces_positive_degree [CharZero K] {p : MvPolynomial ι K} (hp : 1 < p.totalDegree) :
    ∃ i : ι, 0 < (pderiv i p).totalDegree ∧ (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨d, hd, hddeg⟩ := Finset.exists_mem_eq_sup p.support
    (MvPolynomial.support_nonempty.mpr hp0) (fun d : ι →₀ ℕ => d.degree)
  change p.totalDegree = d.degree at hddeg
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hddeg
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hsingle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  let b := d - Finsupp.single i 1
  have hbd : b + Finsupp.single i 1 = d := tsub_add_cancel_of_le hsingle
  have hdeg (e : ι →₀ ℕ) : (e + Finsupp.single i 1).degree = e.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hbdeg : b.degree + 1 = p.totalDegree := by rw [← hdeg, hbd, hddeg]
  have hbcoeff : (pderiv i p).coeff b ≠ 0 := by
    rw [coeff_pderiv, hbd]
    exact mul_ne_zero (mem_support_iff.mp hd) (by exact_mod_cast Nat.succ_ne_zero (b i))
  refine ⟨i, ?_, ?_⟩
  · have h := le_totalDegree (p := pderiv i p) (mem_support_iff.mpr hbcoeff)
    change b.degree ≤ _ at h
    omega
  · have hbound : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
      apply Finset.sup_le
      intro e he
      have hc := mem_support_iff.mp he
      rw [coeff_pderiv] at hc
      have hm := le_totalDegree (p := p)
        (mem_support_iff.mpr (left_ne_zero_of_mul hc))
      change (e + Finsupp.single i 1).degree ≤ _ at hm
      rw [hdeg] at hm
      change e.degree ≤ p.totalDegree - 1
      omega
    omega

private lemma degree_one_is_single {d : ι →₀ ℕ} (h : d.degree = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  classical
  have hd0 : d ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hs : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨e, he⟩ := le_iff_exists_add.mp hs
  have he0 : e = 0 := by
    apply (Finsupp.degree_eq_zero_iff e).mp
    rw [he, map_add, Finsupp.degree_single] at h
    omega
  exact ⟨i, by simp [he, he0]⟩

private def linearForm [Fintype ι] (c : K) (a : ι → K) : MvPolynomial ι K :=
  C c + ∑ i, C (a i) * X i

private lemma coeff_linearForm_zero [Fintype ι] (c : K) (a : ι → K) :
    (linearForm c a).coeff 0 = c := by
  classical
  simp [linearForm, coeff_C_mul, coeff_sum]

private lemma coeff_linearForm_single [Fintype ι] (c : K) (a : ι → K) (i : ι) :
    (linearForm c a).coeff (Finsupp.single i 1) = a i := by
  classical
  have hz : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  simp [linearForm, coeff_C_mul, coeff_sum, coeff_single_X, hz]

private lemma eq_linearForm [Fintype ι] {p : MvPolynomial ι K} (hp : p.totalDegree ≤ 1) :
    p = linearForm (p.coeff 0) (fun i => p.coeff (Finsupp.single i 1)) := by
  classical
  ext d
  by_cases hd0 : d = 0
  · subst d
    rw [coeff_linearForm_zero]
  by_cases hd1 : d.degree = 1
  · obtain ⟨i, rfl⟩ := degree_one_is_single hd1
    rw [coeff_linearForm_single]
  have hd : 1 < d.degree := by
    have hnon : d.degree ≠ 0 := fun h => hd0 ((Finsupp.degree_eq_zero_iff d).mp h)
    omega
  have hc : p.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt (hp.trans_lt hd)
  have hs (i : ι) : d ≠ Finsupp.single i 1 := by
    rintro rfl
    simp at hd
  simp [hc, linearForm, coeff_C_mul, coeff_sum, coeff_X, coeff_C, Ne.symm hd0,
    fun i => (hs i).symm]

private lemma affineShift_linearForm [Fintype ι] (σ : K →+* K)
    (inc : ι → K) (c : K) (a : ι → K) :
    affineShift σ inc (linearForm c a) =
      linearForm (σ c + ∑ i, σ (a i) * inc i) (σ ∘ a) := by
  simp only [linearForm, affineShift, map_add, map_sum, map_mul, eval₂Hom_C,
    RingHom.comp_apply, eval₂Hom_X', Function.comp_apply, mul_add, Finset.sum_add_distrib]
  have hc : (∑ i, C (σ (a i)) * C (inc i) : MvPolynomial ι K) =
      C (∑ i, σ (a i) * inc i) := by simp [map_sum, map_mul]
  rw [hc]
  abel

theorem independence_of_no_telescoping [CharZero K] [Fintype ι] (m : MonomialOrder ι)
    (σ : K →+* K) (τ : A →+* A) (emb : K →+* A)
    (inc : ι → K) (seq : ι → A)
    (hemb : Function.Injective emb)
    (hσ : ∀ k, τ (emb k) = emb (σ k))
    (hseq : ∀ i, τ (seq i) = seq i + emb (inc i))
    (hno : ∀ (c : K) (a : ι → K), (∀ i, σ (a i) = a i) →
      σ c + (∑ i, a i * inc i) = c → ∀ i, a i = 0) :
    Function.Injective (eval₂Hom emb seq) := by
  classical
  apply (injective_iff_map_eq_zero (f := eval₂Hom emb seq)).mpr
  intro p hp
  by_contra hp0
  let invariant := {q : MvPolynomial ι K | 0 < q.totalDegree ∧ affineShift σ inc q = q}
  have hnon : invariant.Nonempty := invariant_of_relation m σ τ emb inc seq hemb hσ hseq
    ⟨p, hp0, hp⟩
  have wf : WellFounded fun p q : MvPolynomial ι K => p.totalDegree < q.totalDegree :=
    InvImage.wf MvPolynomial.totalDegree wellFounded_lt
  obtain ⟨q, hq, hmin⟩ := wf.has_min invariant hnon
  have hqpos : 0 < q.totalDegree := hq.1
  have hqfix : affineShift σ inc q = q := hq.2
  have hqdeg : q.totalDegree ≤ 1 := by
    by_contra! hh
    obtain ⟨i, hi0, hi⟩ := partial_reduces_positive_degree hh
    have hfix : affineShift σ inc (pderiv i q) = pderiv i q := by
      rw [← pderiv_affineShift, hqfix]
    exact hmin (pderiv i q) ⟨hi0, hfix⟩ hi
  let a : ι → K := fun i => q.coeff (Finsupp.single i 1)
  let c := q.coeff 0
  have hr : q = linearForm c a := eq_linearForm hqdeg
  have hl : linearForm (σ c + ∑ i, σ (a i) * inc i) (σ ∘ a) = linearForm c a := by
    simpa only [hr, affineShift_linearForm] using hqfix
  have hc (i : ι) : σ (a i) = a i := by
    have hh := congrArg (coeff (Finsupp.single i 1)) hl
    simpa only [coeff_linearForm_single, Function.comp_apply] using hh
  have hconst := congrArg (coeff 0) hl
  simp only [coeff_linearForm_zero, hc] at hconst
  have ha : ∀ i, a i = 0 := hno c a hc hconst
  have hzero : q.totalDegree = 0 := by
    rw [hr]
    simp [linearForm, ha]
  omega

end OMA.AffineDifference

open scoped LaurentSeries BigOperators RatFunc
open HahnSeries


namespace OMA.RationalTelescoping

private def coefficientAt (x : ℚ) (k : ℕ) : RatFunc ℚ →+ ℚ where
  toFun f := (((RatFunc.laurent x f : RatFunc ℚ) : ℚ⸨X⸩)).coeff (-(k : ℤ))
  map_zero' := by simp
  map_add' _ _ := by simp [HahnSeries.coeff_add]

private lemma coefficientAt_div_eq_zero (x : ℚ) {k : ℕ} (hk : k ≠ 0)
    (p q : Polynomial ℚ) (hq : q.eval x ≠ 0) :
    coefficientAt x k (algebraMap _ _ p / algebraMap _ _ q) = 0 := by
  have hu : IsUnit (Polynomial.taylor x q : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
      Polynomial.taylor_coeff_zero, isUnit_iff_ne_zero]
    exact hq
  have hpower : ∃ g : PowerSeries ℚ,
      ((g : PowerSeries ℚ) : ℚ⸨X⸩) =
        (algebraMap _ _ (Polynomial.taylor x p) / algebraMap _ _ (Polynomial.taylor x q) :
          RatFunc ℚ) := by
    obtain ⟨u, hu⟩ := hu
    refine ⟨(Polynomial.taylor x p : PowerSeries ℚ) * ↑u⁻¹, ?_⟩
    have he : ((↑u⁻¹ : PowerSeries ℚ) : ℚ⸨X⸩) =
        (((↑u : PowerSeries ℚ) : ℚ⸨X⸩))⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_left
      change (ofPowerSeries ℤ ℚ) (↑u⁻¹) * (ofPowerSeries ℤ ℚ) (↑u) = 1
      rw [← map_mul]
      simp
    change (((Polynomial.taylor x p : PowerSeries ℚ) * ↑u⁻¹ : PowerSeries ℚ) : ℚ⸨X⸩) =
      (((Polynomial.taylor x p : RatFunc ℚ) / (Polynomial.taylor x q : RatFunc ℚ) :
        RatFunc ℚ) : ℚ⸨X⸩)
    rw [PowerSeries.coe_mul, he, hu, RatFunc.coe_coe, RatFunc.coe_coe]
    simp [div_eq_mul_inv]
  obtain ⟨g, hg⟩ := hpower
  change (((RatFunc.laurent x (algebraMap _ _ p / algebraMap _ _ q)) : ℚ⸨X⸩)).coeff
    (-(k : ℤ)) = 0
  rw [RatFunc.laurent_div, ← hg, PowerSeries.coeff_coe, if_pos (by omega)]

private lemma coefficientAt_finite (r : ℚ) {k : ℕ} (hk : k ≠ 0) (f : RatFunc ℚ) :
    (Function.support fun z : ℤ => coefficientAt (r + z) k f).Finite := by
  have h : ({x : ℚ | f.denom.IsRoot x} : Set ℚ).Finite :=
    Polynomial.finite_setOfPred_isRoot f.denom_ne_zero
  have hi : Function.Injective (fun z : ℤ => r + (z : ℚ)) :=
    fun _ _ hab => Int.cast_injective (add_left_cancel hab)
  refine (h.preimage hi.injOn).subset ?_
  intro z hz
  change f.denom.eval (r + (z : ℚ)) = 0
  by_contra hne
  apply hz
  rw [← f.num_div_denom]
  exact coefficientAt_div_eq_zero _ hk _ _ hne

private lemma coefficientAt_shift (r : ℚ) (k : ℕ) (f : RatFunc ℚ) :
    coefficientAt r k (RatFunc.laurent 1 f) = coefficientAt (r + 1) k f := by
  change (((RatFunc.laurent r (RatFunc.laurent 1 f)) : ℚ⸨X⸩)).coeff _ = _
  rw [RatFunc.laurent_laurent]
  rfl

lemma orbitSum_difference (r : ℚ) {k : ℕ} (hk : k ≠ 0) (f : RatFunc ℚ) :
    (∑ᶠ z : ℤ, coefficientAt (r + z) k (RatFunc.laurent 1 f - f)) = 0 := by
  let a : ℤ → ℚ := fun z => coefficientAt (r + z) k f
  have ha : (Function.support a).Finite := coefficientAt_finite r hk f
  let e : ℤ ≃ ℤ := Equiv.addRight (1 : ℤ)
  have he : (Function.support (a ∘ e)).Finite :=
    ha.preimage e.injective.injOn
  change (∑ᶠ z : ℤ, coefficientAt (r + z) k (RatFunc.laurent 1 f - f)) = 0
  have hcast (z : ℤ) : r + (z : ℚ) + 1 = r + ((z + 1 : ℤ) : ℚ) := by
    simp [add_assoc]
  simp_rw [map_sub, coefficientAt_shift, hcast]
  change (∑ᶠ z : ℤ, ((a ∘ e) z - a z)) = 0
  rw [finsum_sub_distrib he ha]
  change (∑ᶠ z : ℤ, a (e z)) - (∑ᶠ z : ℤ, a z) = 0
  rw [finsum_comp_equiv e, sub_self]

/-- The negative-power term with coefficient one at the pole a. -/
def pole (a : ℚ) (j : ℕ) : RatFunc ℚ :=
  ((RatFunc.X - RatFunc.C a) ^ j)⁻¹

lemma coefficientAt_pole (x a : ℚ) (k j : ℕ) (hk : k ≠ 0) :
    coefficientAt x k (pole a j) = if x = a ∧ k = j then 1 else 0 := by
  by_cases h : x = a
  · subst x
    change (((RatFunc.laurent a (pole a j) : RatFunc ℚ) : ℚ⸨X⸩)).coeff _ = _
    simp only [pole, map_inv₀, map_pow, map_sub, RatFunc.laurent_X, RatFunc.laurent_C,
      add_sub_cancel_right, RatFunc.coe_X, true_and]
    rw [← zpow_natCast, ← zpow_neg, ← RatFunc.single_zpow, HahnSeries.coeff_single]
    simp
  · rw [if_neg (fun hc => h hc.1)]
    have hf : pole a j =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) ((Polynomial.X - Polynomial.C a) ^ j) := by
      simp [pole, one_div, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hf]
    exact coefficientAt_div_eq_zero x hk _ _ (by simpa using pow_ne_zero j (sub_ne_zero.mpr h))

private lemma coefficientAt_smul (x : ℚ) (k : ℕ) (c : ℚ) (f : RatFunc ℚ) :
    coefficientAt x k (RatFunc.C c * f) = c * coefficientAt x k f := by
  change (((RatFunc.laurent x (RatFunc.C c * f) : RatFunc ℚ) : ℚ⸨X⸩)).coeff _ = _
  have hc : (((RatFunc.C c : RatFunc ℚ) : ℚ⸨X⸩)) = HahnSeries.C c := by
    have hh := (RatFunc.coe_coe (Polynomial.C c)).symm
    change (algebraMap (RatFunc ℚ) ℚ⸨X⸩)
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c)) = _ at hh
    simpa only [RatFunc.algebraMap_C, Polynomial.coe_C, PowerSeries.coe_C] using hh
  rw [map_mul, RatFunc.laurent_C, map_mul, hc, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

private def orbitCoefficient (r : ℚ) (k : ℕ) (hk : k ≠ 0) : RatFunc ℚ →+ ℚ where
  toFun f := ∑ᶠ z : ℤ, coefficientAt (r + z) k f
  map_zero' := by simp
  map_add' f g := by
    simp_rw [map_add]
    exact finsum_add_distrib (coefficientAt_finite r hk f) (coefficientAt_finite r hk g)

open Classical in
private lemma orbitCoefficient_pole (r a : ℚ) (k j : ℕ) (hk : k ≠ 0) :
    orbitCoefficient r k hk (pole a j) =
      if (∃ z : ℤ, r + (z : ℚ) = a) ∧ k = j then 1 else 0 := by
  classical
  change (∑ᶠ z : ℤ, coefficientAt (r + z) k (pole a j)) = _
  by_cases h : ∃ z : ℤ, r + (z : ℚ) = a
  · rcases h with ⟨z, hz⟩
    rw [finsum_eq_single _ z]
    · have hz' : ∃ z : ℤ, r + (z : ℚ) = a := ⟨z, hz⟩
      simp [coefficientAt_pole _ _ _ _ hk, hz, hz']
    · intro b hb
      rw [coefficientAt_pole _ _ _ _ hk, if_neg]
      rintro ⟨he, _⟩
      exact hb (Int.cast_injective (add_left_cancel (he.trans hz.symm)))
  · have hn (z : ℤ) : r + (z : ℚ) ≠ a := fun he => h ⟨z, he⟩
    simp [coefficientAt_pole _ _ _ _ hk, hn]

private lemma orbitCoefficient_scaled (r : ℚ) (k : ℕ) (hk : k ≠ 0) (c : ℚ) (f : RatFunc ℚ) :
    orbitCoefficient r k hk (RatFunc.C c * f) = c * orbitCoefficient r k hk f := by
  change (∑ᶠ z : ℤ, coefficientAt (r + z) k (RatFunc.C c * f)) =
    c * (∑ᶠ z : ℤ, coefficientAt (r + z) k f)
  simp_rw [coefficientAt_smul, mul_comm c]
  exact (finsum_smul (fun z : ℤ => coefficientAt (r + z) k f) c).symm

/-- The differences of \(H_{n-1}^{(j)}\) and \(H_{2n}^{(j)}\),
as rational functions of the index \(n\). -/
def firstIncrement (j : ℕ) : RatFunc ℚ :=
  pole 0 j

def secondIncrement (j : ℕ) : RatFunc ℚ :=
  RatFunc.C ((1 / 2 : ℚ) ^ j) * (pole (-1 / 2) j + pole (-1) j)

private lemma half_class_excludes_int (a : ℤ) :
    ¬ ∃ z : ℤ, (-1 / 2 : ℚ) + (z : ℚ) = (a : ℚ) := by
  rintro ⟨z, hz⟩
  have h : 2 * z = 2 * a + 1 := by
    exact_mod_cast (show 2 * (z : ℚ) = 2 * (a : ℚ) + 1 by linarith)
  omega

private lemma integer_class_excludes_half :
    ¬ ∃ z : ℤ, (0 : ℚ) + (z : ℚ) = -1 / 2 := by
  rintro ⟨z, hz⟩
  have h : 2 * z = -1 := by
    exact_mod_cast (show 2 * (z : ℚ) = -1 by linarith)
  omega

theorem no_rational_telescoping (s : Finset ℕ) (h0 : 0 ∉ s)
    (a b : ℕ → ℚ) (f : RatFunc ℚ)
    (h : (∑ j ∈ s, (RatFunc.C (a j) * firstIncrement j +
      RatFunc.C (b j) * secondIncrement j)) = RatFunc.laurent 1 f - f) :
    ∀ j ∈ s, a j = 0 ∧ b j = 0 := by
  classical
  have hhalf : ∀ k ∈ s, b k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun he => h0 (he ▸ hk)
    let L := orbitCoefficient (-1 / 2 : ℚ) k hk0
    have hL := congrArg L h
    change _ = (∑ᶠ z : ℤ, coefficientAt ((-1 / 2 : ℚ) + z) k
      (RatFunc.laurent 1 f - f)) at hL
    rw [orbitSum_difference _ hk0 f, map_sum] at hL
    have hno0 : ¬ ∃ z : ℤ, (-1 / 2 : ℚ) + (z : ℚ) = 0 := by
      simpa using half_class_excludes_int 0
    have hno1 : ¬ ∃ z : ℤ, (-1 / 2 : ℚ) + (z : ℚ) = -1 := by
      simpa using half_class_excludes_int (-1)
    have hyes : ∃ z : ℤ, (-1 / 2 : ℚ) + (z : ℚ) = -1 / 2 := ⟨0, by simp⟩
    have hterm (j : ℕ) :
        L (RatFunc.C (a j) * firstIncrement j + RatFunc.C (b j) * secondIncrement j) =
          if k = j then b j * (1 / 2 : ℚ) ^ j else 0 := by
      dsimp only [L]
      simp only [firstIncrement, secondIncrement, map_add, orbitCoefficient_scaled,
        orbitCoefficient_pole, hno0, hno1, hyes, false_and, true_and, if_false,
        mul_zero, zero_add]
      split <;> simp
    simp_rw [hterm] at hL
    have hkval : b k * (1 / 2 : ℚ) ^ k = 0 := by simpa [hk, eq_comm] using hL
    exact (mul_eq_zero.mp hkval).resolve_right (pow_ne_zero _ (by norm_num))
  intro k hk
  refine ⟨?_, hhalf k hk⟩
  have hk0 : k ≠ 0 := fun he => h0 (he ▸ hk)
  let L := orbitCoefficient 0 k hk0
  have hL := congrArg L h
  change _ = (∑ᶠ z : ℤ, coefficientAt ((0 : ℚ) + z) k
    (RatFunc.laurent 1 f - f)) at hL
  rw [orbitSum_difference _ hk0 f, map_sum] at hL
  have hyes : ∃ z : ℤ, (0 : ℚ) + (z : ℚ) = 0 := ⟨0, by simp⟩
  have hterm (j : ℕ) (hj : j ∈ s) :
      L (RatFunc.C (a j) * firstIncrement j + RatFunc.C (b j) * secondIncrement j) =
        if k = j then a j else 0 := by
    dsimp only [L]
    rw [hhalf j hj]
    simp only [map_zero, zero_mul, add_zero, firstIncrement, orbitCoefficient_scaled,
      orbitCoefficient_pole, hyes, true_and]
    split <;> simp
  have hr := Finset.sum_congr rfl hterm
  rw [hr] at hL
  simpa [hk, eq_comm] using hL

end OMA.RationalTelescoping

open Filter
open scoped nonZeroDivisors


namespace OMA.RationalSequences

abbrev SequenceGerm := Germ (atTop : Filter ℕ) ℚ

def forward : SequenceGerm →+* SequenceGerm where
  toFun f := f.compTendsto (fun n => n + 1) (tendsto_add_atTop_nat 1)
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := f.inductionOn fun _f => g.inductionOn fun _g => rfl
  map_mul' f g := f.inductionOn fun _f => g.inductionOn fun _g => rfl

private def polynomialValues : Polynomial ℚ →+* (ℕ → ℚ) where
  toFun p n := p.eval (n : ℚ)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' p q := by ext; simp
  map_mul' p q := by ext; simp

def polynomialAtNat : Polynomial ℚ →+* SequenceGerm :=
  (Germ.coeRingHom atTop).comp polynomialValues

private lemma eventually_polynomial_nonzero (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≠ 0 :=
  tendsto_natCast_atTop_atTop.eventually (p.eventually_atTop_not_isRoot hp)

private lemma polynomialAtNat_isUnit (p : (Polynomial ℚ)⁰) :
    IsUnit (polynomialAtNat (p : Polynomial ℚ)) := by
  let v : SequenceGerm := (fun n : ℕ => ((p : Polynomial ℚ).eval (n : ℚ))⁻¹ : ℕ → ℚ)
  have hh : polynomialAtNat (p : Polynomial ℚ) * v = 1 := by
    change ((fun n : ℕ => (p : Polynomial ℚ).eval (n : ℚ) *
      ((p : Polynomial ℚ).eval (n : ℚ))⁻¹ : ℕ → ℚ) : SequenceGerm) =
      ((fun _ : ℕ => 1 : ℕ → ℚ) : SequenceGerm)
    rw [Germ.coe_eq]
    exact (eventually_polynomial_nonzero p (mem_nonZeroDivisors_iff_ne_zero.mp p.property)).mono
      (fun _ h => mul_inv_cancel₀ h)
  exact ⟨⟨polynomialAtNat p, v, hh, by simpa [mul_comm] using hh⟩, rfl⟩

def atNat : RatFunc ℚ →+* SequenceGerm :=
  IsLocalization.lift polynomialAtNat_isUnit

@[simp]
theorem atNat_poly (p : Polynomial ℚ) :
    atNat (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) = polynomialAtNat p :=
  IsLocalization.lift_eq polynomialAtNat_isUnit p

@[simp]
theorem atNat_C (c : ℚ) :
    atNat (RatFunc.C c) = ((fun _ : ℕ => c : ℕ → ℚ) : SequenceGerm) := by
  rw [← RatFunc.algebraMap_C, atNat_poly]
  change ((fun n : ℕ => (Polynomial.C c).eval (n : ℚ) : ℕ → ℚ) : SequenceGerm) = _
  simp [Polynomial.eval_C]

theorem atNat_injective : Function.Injective atNat := atNat.injective

private def translation : RatFunc ℚ →+* RatFunc ℚ :=
  RatFunc.laurentAux (1 : ℚ)

theorem atNat_translation (f : RatFunc ℚ) : atNat (translation f) = forward (atNat f) := by
  have he : atNat.comp translation = forward.comp atNat := by
    apply IsLocalization.ringHom_ext (Polynomial ℚ)⁰
    apply RingHom.ext
    intro p
    change atNat (RatFunc.laurent (1 : ℚ) (algebraMap (Polynomial ℚ) (RatFunc ℚ) p)) =
      forward (atNat (algebraMap (Polynomial ℚ) (RatFunc ℚ) p))
    simp only [RatFunc.laurent_algebraMap, atNat_poly]
    change ((fun n : ℕ => (Polynomial.taylor (1 : ℚ) p).eval (n : ℚ) : ℕ → ℚ) : SequenceGerm)
      = ((fun n : ℕ => p.eval ((n + 1 : ℕ) : ℚ) : ℕ → ℚ) : SequenceGerm)
    congr
    funext n
    rw [Polynomial.taylor_eval]
    norm_cast
  exact RingHom.congr_fun he f

private lemma fixedGerm_constant {g : SequenceGerm} (h : forward g = g) :
    ∃ c : ℚ, g = ((fun _ : ℕ => c : ℕ → ℚ) : SequenceGerm) := by
  revert h
  induction g using Germ.inductionOn with
  | h u =>
    intro h
    change ((fun n : ℕ => u (n + 1) : ℕ → ℚ) : SequenceGerm) = (u : SequenceGerm) at h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Germ.coe_eq.mp h)
    refine ⟨u N, Germ.coe_eq.mpr (eventually_atTop.mpr ⟨N, ?_⟩)⟩
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      exact (hN (N + k) (Nat.le_add_right N k)).trans (ih (Nat.le_add_right N k))

theorem rational_shift_fixed {f : RatFunc ℚ} (h : RatFunc.laurent (1 : ℚ) f = f) :
    ∃ c : ℚ, f = RatFunc.C c := by
  have hfix : forward (atNat f) = atNat f := by
    rw [← atNat_translation]
    exact congrArg atNat h
  obtain ⟨c, hc⟩ := fixedGerm_constant hfix
  exact ⟨c, atNat_injective (hc.trans (atNat_C c).symm)⟩

end OMA.RationalSequences

namespace OMA.WZHarmonic

open Filter OMA.RationalTelescoping OMA.RationalSequences
open scoped BigOperators

private lemma atNat_X :
    atNat (RatFunc.X : RatFunc ℚ) = ((fun n : ℕ => (n : ℚ)) : SequenceGerm) := by
  rw [← RatFunc.algebraMap_X, atNat_poly]
  change ((fun n : ℕ => (Polynomial.X : Polynomial ℚ).eval (n : ℚ)) : SequenceGerm) = _
  simp

private lemma atNat_inv (f : RatFunc ℚ) : atNat f⁻¹ = (atNat f)⁻¹ := by
  by_cases hf : f = 0
  · subst f
    rw [inv_zero, map_zero]
    change ((fun _ : ℕ => (0 : ℚ)) : SequenceGerm) =
      ((fun _ : ℕ => (0 : ℚ)⁻¹) : SequenceGerm)
    exact congrArg Germ.ofFun (funext fun _ => inv_zero.symm)
  · symm
    apply inv_eq_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hf, map_one]

private lemma atNat_pole (a : ℚ) (j : ℕ) :
    atNat (pole a j) = ((fun n : ℕ => (((n : ℚ) - a) ^ j)⁻¹) : SequenceGerm) := by
  rw [pole, atNat_inv, map_pow, map_sub, atNat_X, atNat_C]
  rfl

def harmonic (j n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range n, (((r + 1 : ℕ) : ℚ) ^ j)⁻¹

private lemma harmonic_succ (j n : ℕ) :
    harmonic j (n + 1) = harmonic j n + (((n + 1 : ℕ) : ℚ) ^ j)⁻¹ := by
  simp [harmonic, Finset.sum_range_succ]

def first (j : ℕ) : SequenceGerm :=
  (fun n : ℕ => harmonic j (n - 1) : ℕ → ℚ)

def second (j : ℕ) : SequenceGerm :=
  (fun n : ℕ => harmonic j (2 * n) : ℕ → ℚ)

theorem forward_first (j : ℕ) : forward (first j) = first j + atNat (firstIncrement j) := by
  rw [firstIncrement, atNat_pole]
  change ((fun n : ℕ => harmonic j (n + 1 - 1)) : SequenceGerm) =
    ((fun n : ℕ => harmonic j (n - 1) + (((n : ℚ) - 0) ^ j)⁻¹) : SequenceGerm)
  rw [Germ.coe_eq]
  apply eventually_atTop.mpr
  refine ⟨1, ?_⟩
  intro n hn
  have he : n - 1 + 1 = n := by omega
  have h := harmonic_succ j (n - 1)
  rw [he] at h
  simpa using h

private lemma reciprocal_scale (n : ℚ) (u : ℚ) (j : ℕ) :
    ((2 * (n + u)) ^ j)⁻¹ = (1 / 2 : ℚ) ^ j * ((n + u) ^ j)⁻¹ := by
  simp [one_div, mul_pow, mul_inv_rev, inv_pow, mul_comm]

theorem forward_second (j : ℕ) : forward (second j) = second j + atNat (secondIncrement j) := by
  rw [secondIncrement, map_mul, map_add, atNat_C, atNat_pole, atNat_pole]
  change ((fun n : ℕ => harmonic j (2 * (n + 1))) : SequenceGerm) =
    ((fun n : ℕ => harmonic j (2 * n) + (1 / 2 : ℚ) ^ j *
      ((((n : ℚ) - (-1 / 2)) ^ j)⁻¹ + ((((n : ℚ) - (-1)) ^ j)⁻¹))) : SequenceGerm)
  congr
  funext n
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ, harmonic_succ]
  push_cast
  rw [show (2 : ℚ) * (n : ℚ) + 1 = 2 * ((n : ℚ) + 1 / 2) by ring,
    show (2 : ℚ) * ((n : ℚ) + 1 / 2) + 1 = 2 * ((n : ℚ) + 1) by ring]
  rw [reciprocal_scale, reciprocal_scale]
  rw [show (n : ℚ) - (-1 / 2) = (n : ℚ) + 1 / 2 by ring, sub_neg_eq_add]
  ring

end OMA.WZHarmonic

namespace OMA.WZHarmonic

open Filter OMA.RationalSequences OMA.RationalTelescoping OMA.AffineDifference
open scoped BigOperators

abbrev HarmonicIndex (s : Finset ℕ) := (↥s) ⊕ (↥s)

def harmonicFamily (s : Finset ℕ) : HarmonicIndex s → SequenceGerm :=
  Sum.elim (fun j => first j.val) (fun j => second j.val)

private def harmonicIncrements (s : Finset ℕ) : HarmonicIndex s → RatFunc ℚ :=
  Sum.elim (fun j => firstIncrement j.val) (fun j => secondIncrement j.val)

theorem harmonic_independent (s : Finset ℕ) (h0 : 0 ∉ s) :
    Function.Injective (MvPolynomial.eval₂Hom atNat (harmonicFamily s)) := by
  classical
  let equiv := Fintype.equivFin (HarmonicIndex s)
  let order : LinearOrder (HarmonicIndex s) := LinearOrder.lift' equiv equiv.injective
  have wf : @WellFoundedGT (HarmonicIndex s) order.toLT := by
    constructor
    change WellFounded (InvImage (fun a b : Fin (Fintype.card (HarmonicIndex s)) => b < a)
      (fun i : HarmonicIndex s => equiv i))
    exact InvImage.wf _ wellFounded_gt
  let shift : RatFunc ℚ →+* RatFunc ℚ := RatFunc.laurentAux 1
  refine independence_of_no_telescoping (@MonomialOrder.degLex _ order wf) shift forward atNat
    (harmonicIncrements s) (harmonicFamily s) atNat_injective ?_ ?_ ?_
  · intro f
    exact (atNat_translation f).symm
  · intro i
    rcases i with j | j
    · exact forward_first j.val
    · exact forward_second j.val
  · intro constant coefs hfixed hlinear
    have hc : ∀ i : HarmonicIndex s, ∃ r : ℚ, coefs i = RatFunc.C r :=
      fun i => rational_shift_fixed (hfixed i)
    choose scalars hs using hc
    let a (j : ℕ) : ℚ := if h : j ∈ s then scalars (Sum.inl ⟨j, h⟩) else 0
    let b (j : ℕ) : ℚ := if h : j ∈ s then scalars (Sum.inr ⟨j, h⟩) else 0
    have hsumA : (∑ j : ↥s, coefs (Sum.inl j) * firstIncrement j.val) =
        ∑ j ∈ s, RatFunc.C (a j) * firstIncrement j := by
      rw [← Finset.sum_coe_sort s (fun j => RatFunc.C (a j) * firstIncrement j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hs]
      simp [a, j.property]
    have hsumB : (∑ j : ↥s, coefs (Sum.inr j) * secondIncrement j.val) =
        ∑ j ∈ s, RatFunc.C (b j) * secondIncrement j := by
      rw [← Finset.sum_coe_sort s (fun j => RatFunc.C (b j) * secondIncrement j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hs]
      simp [b, j.property]
    have hsum : (∑ i : HarmonicIndex s, coefs i * harmonicIncrements s i) =
        ∑ j ∈ s, (RatFunc.C (a j) * firstIncrement j + RatFunc.C (b j) * secondIncrement j) := by
      rw [Fintype.sum_sum_type]
      change ((∑ j : ↥s, coefs (Sum.inl j) * firstIncrement j.val) +
        ∑ j : ↥s, coefs (Sum.inr j) * secondIncrement j.val) = _
      rw [hsumA, hsumB, Finset.sum_add_distrib]
    have htel : (∑ j ∈ s, (RatFunc.C (a j) * firstIncrement j +
        RatFunc.C (b j) * secondIncrement j)) = RatFunc.laurent (1 : ℚ) (-constant) - (-constant) := by
      rw [hsum] at hlinear
      rw [map_neg]
      change _ = -(shift constant) - (-constant)
      linear_combination hlinear
    intro i
    have hzero := no_rational_telescoping s h0 a b (-constant) htel
    rcases i with j | j
    · rw [hs]
      have ha := (hzero j.val j.property).1
      simp only [a, j.property, dite_true] at ha
      rw [ha, map_zero]
    · rw [hs]
      have hb := (hzero j.val j.property).2
      simp only [b, j.property, dite_true] at hb
      rw [hb, map_zero]

end OMA.WZHarmonic

end HarmonicSequenceAux

section PowerMonomialAux

open MvPolynomial Finset
open scoped BigOperators



namespace OMA.FivePowerSums

abbrev Variables := MvPolynomial (Fin 5) ℚ

private def powersFromElementary (e : Fin 5 → Variables) (i : Fin 5) : Variables :=
  match i.val with
  | 0 => e 0
  | 1 => e 0 ^ 2 - 2 * e 1
  | 2 => e 0 ^ 3 - 3 * e 0 * e 1 + 3 * e 2
  | 3 => e 0 ^ 4 - 4 * e 0 ^ 2 * e 1 + 4 * e 0 * e 2 + 2 * e 1 ^ 2 - 4 * e 3
  | _ => e 0 ^ 5 - 5 * e 0 ^ 3 * e 1 + 5 * e 0 ^ 2 * e 2 + 5 * e 0 * e 1 ^ 2 -
      5 * e 0 * e 3 - 5 * e 1 * e 2 + 5 * e 4

private def elementaryFromPowers (p : Fin 5 → Variables) (i : Fin 5) : Variables :=
  match i.val with
  | 0 => p 0
  | 1 => C (1 / 2) * (p 0 ^ 2 - p 1)
  | 2 => C (1 / 6) * (p 0 ^ 3 - 3 * p 0 * p 1 + 2 * p 2)
  | 3 => C (1 / 24) * (p 0 ^ 4 - 6 * p 0 ^ 2 * p 1 + 3 * p 1 ^ 2 + 8 * p 0 * p 2 - 6 * p 3)
  | _ => C (1 / 120) * (p 0 ^ 5 - 10 * p 0 ^ 3 * p 1 + 15 * p 0 * p 1 ^ 2 +
      20 * p 0 ^ 2 * p 2 - 20 * p 1 * p 2 - 30 * p 0 * p 3 + 24 * p 4)

private lemma map_powersFromElementary (F : Variables →ₐ[ℚ] Variables) (v : Fin 5 → Variables)
    (i : Fin 5) :
    F (powersFromElementary v i) = powersFromElementary (fun j => F (v j)) i := by
  fin_cases i <;>
    simp only [powersFromElementary, map_add, map_sub, map_mul, map_pow, map_ofNat]

private abbrev e (k : ℕ) := esymm (Fin 5) ℚ k
private abbrev p (k : ℕ) := psum (Fin 5) ℚ k

private lemma p1 : p 1 = e 1 := by
  have hh := psum_eq_mul_esymm_sub_sum (Fin 5) ℚ 1 (by decide)
  have hs : ((antidiagonal 1).filter (fun a => a.1 ∈ Set.Ioo 0 1)) = ∅ := by decide +kernel
  simpa [hs] using hh

private lemma p2 : p 2 = e 1 ^ 2 - 2 * e 2 := by
  change psum (Fin 5) ℚ 2 = _
  have hh := psum_eq_mul_esymm_sub_sum (Fin 5) ℚ 2 (by decide)
  have hs : ((antidiagonal 2).filter (fun a => a.1 ∈ Set.Ioo 0 2)) = {(1, 1)} := by
    decide +kernel
  rw [hh, hs]
  norm_num [p1]
  ring

private lemma p3 : p 3 = e 1 ^ 3 - 3 * e 1 * e 2 + 3 * e 3 := by
  change psum (Fin 5) ℚ 3 = _
  have hh := psum_eq_mul_esymm_sub_sum (Fin 5) ℚ 3 (by decide)
  have hs : ((antidiagonal 3).filter (fun a => a.1 ∈ Set.Ioo 0 3)) =
      {(1, 2), (2, 1)} := by decide +kernel
  rw [hh, hs]
  norm_num [p1, p2]
  ring

private lemma p4 : p 4 = e 1 ^ 4 - 4 * e 1 ^ 2 * e 2 + 4 * e 1 * e 3 + 2 * e 2 ^ 2 - 4 * e 4 := by
  change psum (Fin 5) ℚ 4 = _
  have hh := psum_eq_mul_esymm_sub_sum (Fin 5) ℚ 4 (by decide)
  have hs : ((antidiagonal 4).filter (fun a => a.1 ∈ Set.Ioo 0 4)) =
      {(1, 3), (2, 2), (3, 1)} := by decide +kernel
  rw [hh, hs]
  norm_num [p1, p2, p3]
  ring

private lemma p5 : p 5 = e 1 ^ 5 - 5 * e 1 ^ 3 * e 2 + 5 * e 1 ^ 2 * e 3 + 5 * e 1 * e 2 ^ 2 -
    5 * e 1 * e 4 - 5 * e 2 * e 3 + 5 * e 5 := by
  change psum (Fin 5) ℚ 5 = _
  have hh := psum_eq_mul_esymm_sub_sum (Fin 5) ℚ 5 (by decide)
  have hs : ((antidiagonal 5).filter (fun a => a.1 ∈ Set.Ioo 0 5)) =
      {(1, 4), (2, 3), (3, 2), (4, 1)} := by decide +kernel
  rw [hh, hs]
  norm_num [p1, p2, p3, p4]
  ring

set_option maxHeartbeats 1500000 in
theorem powerSum_eval_injective :
    Function.Injective (aeval (fun i : Fin 5 => p (i.val + 1)) :
      Variables →ₐ[ℚ] Variables) := by
  let H : Variables →ₐ[ℚ] Variables := aeval (powersFromElementary X)
  let G : Variables →ₐ[ℚ] Variables := aeval (elementaryFromPowers X)
  have hGH : G.comp H = AlgHom.id ℚ Variables := by
    apply MvPolynomial.algHom_ext
    intro i
    change G (H (X i)) = X i
    have hx : (fun j : Fin 5 => G (X j)) = elementaryFromPowers X := funext (aeval_X _)
    have hi : H (X i) = powersFromElementary X i := aeval_X _ _
    rw [hi, map_powersFromElementary, hx]
    have hc (r : ℚ) :
        algebraMap Variables (FractionRing Variables) (C r) =
          (r : FractionRing Variables) :=
      map_ratCast ((algebraMap Variables (FractionRing Variables)).comp C) r
    apply IsFractionRing.injective Variables (FractionRing Variables)
    fin_cases i <;>
      simp [powersFromElementary, elementaryFromPowers, hc, map_ofNat] <;> ring
  have hH : Function.Injective H := by
    intro a b h
    have he := congrArg G h
    exact Eq.trans (AlgHom.congr_fun hGH a).symm (he.trans (AlgHom.congr_fun hGH b))
  let E : Variables →ₐ[ℚ] Variables :=
    (symmetricSubalgebra (Fin 5) ℚ).val.comp (esymmAlgHom (Fin 5) ℚ 5)
  have hE : Function.Injective E := Subtype.val_injective.comp
    (esymmAlgHom_injective ℚ (show 5 ≤ Fintype.card (Fin 5) by simp))
  have hx : (fun j : Fin 5 => E (X j)) = fun j => e (j.val + 1) := by
    funext j
    simp [E, esymmAlgHom]
  have heq : aeval (fun i : Fin 5 => p (i.val + 1)) = E.comp H := by
    apply MvPolynomial.algHom_ext
    intro i
    change (aeval (fun i : Fin 5 => p (i.val + 1))) (X i) = E (H (X i))
    rw [aeval_X, show H (X i) = powersFromElementary X i from aeval_X _ _,
      map_powersFromElementary, hx]
    fin_cases i
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
  rw [heq]
  exact hE.comp hH

end OMA.FivePowerSums


namespace OMA.FivePowerSums

open MvPolynomial
open scoped BigOperators

def powerMonomial (e : Fin 5 →₀ ℕ) : Variables :=
  ∏ i : Fin 5, psum (Fin 5) ℚ (i.val + 1) ^ e i

theorem powerMonomial_independent {I : Type*} (e : I → Fin 5 →₀ ℕ)
    (he : Function.Injective e) : LinearIndependent ℚ (powerMonomial ∘ e) := by
  let P : Variables →ₐ[ℚ] Variables :=
    MvPolynomial.aeval (fun i : Fin 5 => psum (Fin 5) ℚ (i.val + 1))
  have hmon (m : Fin 5 →₀ ℕ) :
      P (MvPolynomial.monomial m 1) = powerMonomial m := by
    change aeval _ (MvPolynomial.monomial m 1) = _
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_pow]
    rfl
  have he' := ((MvPolynomial.basisMonomials (Fin 5) ℚ).linearIndependent.comp e he)
  have hl := he'.map' P.toLinearMap (LinearMap.ker_eq_bot.mpr powerSum_eval_injective)
  change LinearIndependent ℚ (fun i => P (MvPolynomial.monomial (e i) 1)) at hl
  simp_rw [hmon] at hl
  exact hl

abbrev DegreePowers (d : ℕ) := {m : Fin 5 →₀ ℕ // m.degree = d}

instance (d : ℕ) : Finite (DegreePowers d) := by
  let f (m : DegreePowers d) (i : Fin 5) : Fin (d + 1) :=
    ⟨m.val i, by have h := Finsupp.le_degree i m.val
                 rw [m.property] at h
                 exact Nat.lt_succ_of_le h⟩
  apply Finite.of_injective f
  intro m n he
  apply Subtype.ext
  ext i
  exact congrArg Fin.val (congrFun he i)

noncomputable instance (d : ℕ) : Fintype (DegreePowers d) := Fintype.ofFinite _

private lemma powerMonomial_isHomogeneous (e : Fin 5 →₀ ℕ) :
    (powerMonomial e).IsHomogeneous (∑ i : Fin 5, (i.val + 1) * e i) := by
  unfold powerMonomial
  apply IsHomogeneous.prod
  intro i _
  apply IsHomogeneous.pow
  unfold MvPolynomial.psum
  change (∑ j : Fin 5, (MvPolynomial.X (R := ℚ) j) ^ (i.val + 1)) ∈
    MvPolynomial.homogeneousSubmodule (Fin 5) ℚ (i.val + 1)
  exact Submodule.sum_mem _ (fun j _ => MvPolynomial.isHomogeneous_X_pow j (i.val + 1))

private def readHomogeneous (d : ℕ) :
    (MvPolynomial.homogeneousSubmodule (Fin 5) ℚ d) →ₗ[ℚ] (DegreePowers d → ℚ) :=
  LinearMap.pi fun m => (MvPolynomial.lcoeff ℚ m.val).comp
    (MvPolynomial.homogeneousSubmodule (Fin 5) ℚ d).subtype

private lemma readHomogeneous_injective (d : ℕ) : Function.Injective (readHomogeneous d) := by
  apply (injective_iff_map_eq_zero (f := readHomogeneous d)).mpr
  intro f hf
  apply Subtype.ext
  ext m
  rw [Submodule.coe_zero, MvPolynomial.coeff_zero]
  by_cases hm : m.degree = d
  · exact congrFun hf ⟨m, hm⟩
  · by_contra! h
    apply hm
    rw [Finsupp.degree_eq_weight_one]
    change Finsupp.weight (1 : Fin 5 → ℕ) m = d
    exact f.property h

theorem powerMonomial_coeff_independent {I : Type*} (d : ℕ) (e : I → Fin 5 →₀ ℕ)
    (he : Function.Injective e) (hd : ∀ i, (∑ j : Fin 5, (j.val + 1) * e i j) = d) :
    LinearIndependent ℚ (fun i => fun m : DegreePowers d => (powerMonomial (e i)).coeff m.val) := by
  let S := MvPolynomial.homogeneousSubmodule (Fin 5) ℚ d
  have hmem (i : I) : powerMonomial (e i) ∈ S := by
    change (powerMonomial (e i)).IsHomogeneous d
    rw [← hd i]
    exact powerMonomial_isHomogeneous (e i)
  let v (i : I) : S := ⟨powerMonomial (e i), hmem i⟩
  have hv : LinearIndependent ℚ v :=
    LinearIndependent.of_comp S.subtype (powerMonomial_independent e he)
  exact hv.map' (readHomogeneous d) (LinearMap.ker_eq_bot.mpr (readHomogeneous_injective d))

end OMA.FivePowerSums

end PowerMonomialAux

section CoefficientRankAux

open scoped Matrix

namespace OMA.CoefficientRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem span_finrank_ge_of_columns {I J : Type*} [Fintype I] [Fintype J]
    (v : I → V) (read : V →ₗ[K] (J → K))
    (h : LinearIndependent K (fun j : J => fun i : I => read (v i) j)) :
    Fintype.card J ≤ Module.finrank K (Submodule.span K (Set.range v)) := by
  let M : Matrix I J K := Matrix.of (fun i j => read (v i) j)
  have hcols : LinearIndependent K Mᵀ.row := h
  have hrank := hcols.rank_matrix
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have hrows : M.row = read ∘ v := rfl
  rw [hrows, Set.range_comp, ← Submodule.map_span, ← LinearMap.range_domRestrict] at hrank
  have hfin := Module.Finite.span_of_finite K (Set.finite_range v)
  rw [← hrank]
  exact LinearMap.finrank_range_le _

theorem span_finrank_le_image_container {I : Type*}
    {V' : Type*} [AddCommGroup V'] [Module K V']
    (v : I → V) (f : V →ₗ[K] V') (hf : Function.Injective f)
    (W : Submodule K V') [Module.Finite K W] (hw : ∀ i, f (v i) ∈ W) :
    Module.finrank K (Submodule.span K (Set.range v)) ≤ Module.finrank K W := by
  have hmap : (Submodule.span K (Set.range v)).map f ≤ W := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hw)
  let U := Submodule.span K (Set.range v)
  have hfin : Module.finrank K (U.map f) = Module.finrank K U := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hf.comp Subtype.val_injective)
  calc
    _ = Module.finrank K (U.map f) := hfin.symm
    _ ≤ _ := Submodule.finrank_mono hmap

end OMA.CoefficientRank

end CoefficientRankAux

section HilbertUpperAux

/-!
# Coefficientwise upper bound for the Example III Hilbert series

The main result is dimensionSeries_le_coeff.
-/

namespace OMA.S_arxiv_2602_08721

open scoped BigOperators

private lemma elementary_rename (e : Equiv.Perm (Fin 5)) (k : ℕ) :
    MvPowerSeries.rename (R := ℚ) e (elementary k) = elementary k := by
  have he : elementary k = (MvPolynomial.esymm (Fin 5) ℚ k : ParamSeries) := by
    unfold elementary MvPolynomial.esymm
    change _ = MvPolynomial.coeToMvPowerSeries.ringHom _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact (MvPolynomial.coe_X i).symm
  rw [he, MvPowerSeries.rename_coe, MvPolynomial.rename_esymm]

private lemma factorPolynomial_rename (e : Equiv.Perm (Fin 5)) (n : ℕ) :
    MvPowerSeries.rename (R := ℚ) e (factorPolynomial n) = factorPolynomial n := by
  unfold factorPolynomial
  rw [← List.sum_map_hom]
  congr 1
  apply List.map_congr_left
  rintro ⟨c, powers⟩ _
  simp [map_prod, elementary_rename]

private lemma rising_rename (e : Equiv.Perm (Fin 5)) (z : ParamSeries) (n : ℕ) :
    MvPowerSeries.rename (R := ℚ) e (rising z n) =
      rising (MvPowerSeries.rename (R := ℚ) e z) n := by
  unfold rising
  let f := MvPowerSeries.rename (R := ℚ) e
  change f.toRingHom (Polynomial.eval₂ MvPowerSeries.C z _) = _
  rw [Polynomial.hom_eval₂]
  congr 2
  apply RingHom.ext
  intro c
  exact MvPowerSeries.rename_C e c

private lemma powerset_rename (e : Equiv.Perm (Fin 5)) (k : ℕ) :
    ((Finset.univ : Finset (Fin 5)).powersetCard k).map
      (Finset.mapEmbedding e.toEmbedding).toEmbedding = Finset.univ.powersetCard k := by
  rw [← Finset.powersetCard_map, Finset.map_univ_equiv]

private def pairSet (ij : Fin 5 × Fin 5) : Finset (Fin 5) := {ij.1, ij.2}

private lemma prod_pairs_as_subsets {M : Type*} [CommMonoid M] (f : Finset (Fin 5) → M) :
    (∏ ij ∈ pairs, f (pairSet ij)) =
      ∏ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, f s := by
  apply Finset.prod_bij (fun ij _ => pairSet ij)
  · exact (by decide +kernel : ∀ ij ∈ pairs, pairSet ij ∈
      (Finset.univ : Finset (Fin 5)).powersetCard 2)
  · exact (by decide +kernel : ∀ ij ∈ pairs, ∀ kl ∈ pairs,
      pairSet ij = pairSet kl → ij = kl)
  · have hs : ∀ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
        ∃ ij ∈ pairs, pairSet ij = s := by
      intro s hs
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨(i, j), by simp [pairs, h], rfl⟩
      · exact ⟨(j, i), by simp [pairs, h], by simp [pairSet, Finset.pair_comm]⟩
    intro s hs'
    rcases hs s hs' with ⟨ij, hij, heq⟩
    exact ⟨ij, hij, heq⟩
  · simp

private lemma numerator_as_subsets (mean : ParamSeries) (n : ℕ) :
    (∏ ij ∈ pairs, rising (1 + mean - MvPowerSeries.X ij.1 - MvPowerSeries.X ij.2) n) =
      ∏ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
        rising (1 + mean - ∑ i ∈ s, MvPowerSeries.X i) n := by
  rw [← prod_pairs_as_subsets]
  apply Finset.prod_congr rfl
  intro ij hij
  have hne : ij.1 ≠ ij.2 := ne_of_lt (Finset.mem_filter.mp hij).2
  simp [pairSet, hne, sub_add_eq_sub_sub]

private lemma inv_rename (e : Equiv.Perm (Fin 5)) (z : ParamSeries) :
    MvPowerSeries.rename (R := ℚ) e z⁻¹ = (MvPowerSeries.rename (R := ℚ) e z)⁻¹ := by
  by_cases h : MvPowerSeries.constantCoeff z = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h,
      MvPowerSeries.inv_eq_zero.mpr (by rwa [MvPowerSeries.constantCoeff_rename]), map_zero]
  · let f := MvPowerSeries.rename (R := ℚ) e
    have hf : MvPowerSeries.constantCoeff (f z) ≠ 0 := by
      simpa [f, MvPowerSeries.constantCoeff_rename] using h
    have h₁ : f z * f z⁻¹ = 1 := by rw [← map_mul, z.mul_inv_cancel h, map_one]
    have h₂ : f z * (f z)⁻¹ = 1 := (f z).mul_inv_cancel hf
    have hz : f z ≠ 0 := fun he => hf (by simp [he])
    exact mul_left_cancel₀ hz (h₁.trans h₂.symm)

lemma summand_rename (e : Equiv.Perm (Fin 5)) (n : ℕ) :
    MvPowerSeries.rename (R := ℚ) e (summand n) = summand n := by
  unfold summand
  dsimp only
  rw [numerator_as_subsets]
  simp only [map_mul, map_pow, map_neg, map_one, factorPolynomial_rename,
    inv_rename, map_prod, rising_rename, map_sub, map_add, map_sum,
    MvPowerSeries.rename_C, elementary_rename, MvPowerSeries.rename_X]
  rw [Equiv.prod_comp e (fun i => rising (1 + MvPowerSeries.X i) (2 * n))]
  congr 2
  let f : Finset (Fin 5) → ParamSeries := fun s =>
    rising (1 + MvPowerSeries.C (1/2 : ℚ) * elementary 1 -
      ∑ i ∈ s, MvPowerSeries.X i) (n - 1)
  have h : ∀ s : Finset (Fin 5), ∑ i ∈ s.map e.toEmbedding, MvPowerSeries.X i =
      ∑ i ∈ s, (MvPowerSeries.X (e i) : ParamSeries) := fun s => Finset.sum_map s _ _
  simp_rw [← h]
  change (∏ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
    f ((Finset.mapEmbedding e.toEmbedding) s)) =
    ∏ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, f s
  have hp := (Finset.prod_map ((Finset.univ : Finset (Fin 5)).powersetCard 2)
    (Finset.mapEmbedding e.toEmbedding).toEmbedding f).symm
  rw [powerset_rename] at hp
  exact hp

lemma coeff_summand_rename (e : Equiv.Perm (Fin 5)) (d : Fin 5 →₀ ℕ) (n : ℕ) :
    MvPowerSeries.coeff (d.embDomain e.toEmbedding) (summand n) =
      MvPowerSeries.coeff d (summand n) := by
  have h := MvPowerSeries.coeff_embDomain_rename e.toEmbedding (summand n) d
  change MvPowerSeries.coeff (d.embDomain e.toEmbedding)
    (MvPowerSeries.rename (R := ℚ) e (summand n)) = _ at h
  rw [summand_rename] at h
  exact h

end OMA.S_arxiv_2602_08721



namespace OMA.S_arxiv_2602_08721

open scoped BigOperators

def weightedTuples (d : ℕ) :=
  { gaps : Fin 5 → Fin (d + 1) // (∑ i : Fin 5, (i.val + 1) * (gaps i).val) = d }

instance (d : ℕ) : Fintype (weightedTuples d) := by
  unfold weightedTuples
  infer_instance

private noncomputable def tuplePowers (d : ℕ) (gaps : weightedTuples d) : Fin 5 →₀ ℕ :=
  let a := fun i => (gaps.val i).val
  Finsupp.equivFunOnFinite.symm
    ![a 4, a 3 + a 4, a 2 + a 3 + a 4, a 1 + a 2 + a 3 + a 4,
      a 0 + a 1 + a 2 + a 3 + a 4]

lemma weightedTuples_upper (d : ℕ) :
    Module.finrank ℚ (coefficientSpace d) ≤ Fintype.card (weightedTuples d) := by
  let seq : weightedTuples d → (ℕ → ℚ) :=
    fun gaps n => MvPowerSeries.coeff (tuplePowers d gaps) (summand (n + 1))
  have hcontain : coefficientSpace d ≤ Submodule.span ℚ (Set.range seq) := by
    apply Submodule.span_mono
    rintro f ⟨powers, hdeg, rfl⟩
    let s := Tuple.sort (fun i => powers i)
    let a : Fin 5 → ℕ := fun i => powers (s i)
    have ha : Monotone a := Tuple.monotone_sort (fun i => powers i)
    have htotal : ∑ i, a i = d := by
      rw [show (∑ i, a i) = ∑ i, powers i from Equiv.sum_comp s (fun i => powers i)]
      simpa only [Finsupp.degree_eq_sum] using hdeg
    simp only [Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton] at htotal
    change a 0 + (a 1 + (a 2 + (a 3 + a 4))) = d at htotal
    have h01 : a 0 ≤ a 1 := ha (by decide)
    have h12 : a 1 ≤ a 2 := ha (by decide)
    have h23 : a 2 ≤ a 3 := ha (by decide)
    have h34 : a 3 ≤ a 4 := ha (by decide)
    let g : Fin 5 → ℕ := ![a 4 - a 3, a 3 - a 2, a 2 - a 1, a 1 - a 0, a 0]
    have hg : ∀ i : Fin 5, g i ≤ d := by
      intro i
      fin_cases i <;> simp [g] <;> omega
    let fv : Fin 5 → Fin (d + 1) := fun i => ⟨g i, Nat.lt_succ_of_le (hg i)⟩
    have hfv : (∑ i : Fin 5, (i.val + 1) * (fv i).val) = d := by
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
        Finset.univ_unique, Finset.sum_singleton]
      change 1 * g 0 + (2 * g 1 + (3 * g 2 + (4 * g 3 + 5 * g 4))) = d
      simp [g]
      omega
    let gaps : weightedTuples d := ⟨fv, hfv⟩
    refine ⟨gaps, ?_⟩
    have he : tuplePowers d gaps = powers.embDomain s.symm.toEmbedding := by
      ext i
      have hi : (powers.embDomain s.symm.toEmbedding) i = a i := by
        have hc := Finsupp.embDomain_apply_self s.symm.toEmbedding powers (s i)
        simpa [a] using hc
      rw [hi]
      simp only [tuplePowers, Finsupp.coe_equivFunOnFinite_symm]
      change (![g 4, g 3 + g 4, g 2 + g 3 + g 4, g 1 + g 2 + g 3 + g 4,
        g 0 + g 1 + g 2 + g 3 + g 4] : Fin 5 → ℕ) i = a i
      fin_cases i <;> simp [g] <;> omega
    funext n
    change MvPowerSeries.coeff (tuplePowers d gaps) (summand (n + 1)) = _
    rw [he, coeff_summand_rename]
  have := Module.Finite.span_of_finite ℚ (Set.finite_range seq)
  exact (Submodule.finrank_mono hcontain).trans (finrank_range_le_card seq)

end OMA.S_arxiv_2602_08721



namespace OMA.S_arxiv_2602_08721

open Finset

private noncomputable def geometric (i : Fin 5) : PowerSeries ℚ :=
  (1 - PowerSeries.X ^ (i.val + 1))⁻¹

private lemma coeff_geometric (i : Fin 5) (d : ℕ) :
    PowerSeries.coeff d (geometric i) = if i.val + 1 ∣ d then 1 else 0 := by
  let k := i.val + 1
  have hk : 0 < k := Nat.succ_pos _
  let f : PowerSeries ℚ := 1 - PowerSeries.X ^ k
  let g := PowerSeries.expand k hk.ne' (PowerSeries.mk (1 : ℕ → ℚ))
  have hunit : PowerSeries.constantCoeff f ≠ 0 := by
    simp [f, zero_pow hk.ne']
  have hg : g * f = 1 := by
    have h := congrArg (PowerSeries.expand k hk.ne') (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
    simpa [g, f, PowerSeries.expand_X] using h
  have h : geometric i = g := by
    change f⁻¹ = g
    calc
      f⁻¹ = (g * f) * f⁻¹ := by rw [hg, one_mul]
      _ = g := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hunit, mul_one]
  rw [h]
  simp [g, k, PowerSeries.coeff_expand]

private lemma hilbert_product :
    (∏ k ∈ Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹ =
      ∏ i : Fin 5, geometric i := by
  let f (i : Fin 5) : PowerSeries ℚ := 1 - PowerSeries.X ^ (i.val + 1)
  have hrep : (∏ i : Fin 5, f i) = ∏ k ∈ Icc 1 5, (1 - PowerSeries.X ^ k : PowerSeries ℚ) := by
    refine Finset.prod_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · intro i _ j _ he
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      change k - 1 + 1 = k
      omega
    · intros
      rfl
  rw [← hrep]
  have hc (i : Fin 5) : PowerSeries.constantCoeff (f i) = 1 := by simp [f]
  have hprod : PowerSeries.constantCoeff (∏ i, f i) ≠ 0 := by simp [map_prod, hc]
  have hg : (∏ i, geometric i) * (∏ i, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    exact PowerSeries.inv_mul_cancel _ (by rw [hc]; norm_num)
  calc
    (∏ i, f i)⁻¹ = ((∏ i, geometric i) * (∏ i, f i)) * (∏ i, f i)⁻¹ := by
      rw [hg, one_mul]
    _ = ∏ i : Fin 5, geometric i := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ hprod, mul_one]

private def dividedAntidiag (d : ℕ) : Finset (Fin 5 →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ d).filter
    (fun powers => ∀ i : Fin 5, i.val + 1 ∣ powers i)

private lemma mem_dividedAntidiag {d : ℕ} {m : Fin 5 →₀ ℕ} :
    m ∈ dividedAntidiag d ↔ (∑ i : Fin 5, m i) = d ∧ ∀ i : Fin 5, i.val + 1 ∣ m i := by
  simp [dividedAntidiag]

private noncomputable def dividedAntidiagEquiv (d : ℕ) :
    ↥(dividedAntidiag d) ≃ weightedTuples d := by
  let w (i : Fin 5) := i.val + 1
  have hpos (i : Fin 5) : 0 < w i := Nat.succ_pos _
  have hbound (m : dividedAntidiag d) (i : Fin 5) : m.val i / w i < d + 1 := by
    have hsum := (mem_dividedAntidiag.mp m.property).1
    have hm : m.val i ≤ d := by
      calc
        m.val i ≤ ∑ j : Fin 5, m.val j :=
          Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = d := hsum
    exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hm)
  refine
    { toFun := fun m => ⟨fun i => ⟨m.val i / w i, hbound m i⟩, ?_⟩
      invFun := fun g => ⟨Finsupp.equivFunOnFinite.symm (fun i => w i * (g.val i).val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hmem := mem_dividedAntidiag.mp m.property
    change (∑ i : Fin 5, w i * (m.val i / w i)) = d
    exact (Finset.sum_congr rfl (fun i _ => Nat.mul_div_cancel' (hmem.2 i))).trans hmem.1
  · apply mem_dividedAntidiag.mpr
    exact ⟨g.property, fun i => dvd_mul_right _ _⟩
  · intro m
    apply Subtype.ext
    ext i
    exact Nat.mul_div_cancel' ((mem_dividedAntidiag.mp m.property).2 i)
  · intro g
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact Nat.mul_div_cancel_left _ (hpos i)

lemma coeff_hilbert_series (d : ℕ) :
    PowerSeries.coeff d ((∏ k ∈ Finset.Icc 1 5,
      (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹) =
      (Fintype.card (weightedTuples d) : ℚ) := by
  rw [hilbert_product, PowerSeries.coeff_prod]
  simp only [coeff_geometric, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies]
  rw [← Finset.sum_filter]
  have hc : (dividedAntidiag d).card = Fintype.card (weightedTuples d) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (dividedAntidiagEquiv d)
  change (∑ _ ∈ dividedAntidiag d, (1 : ℚ)) = _
  simp [hc]

lemma dimensionSeries_le_coeff (d : ℕ) :
    PowerSeries.coeff d dimensionSeries ≤
      PowerSeries.coeff d ((∏ k ∈ Finset.Icc 1 5,
        (1 - PowerSeries.X ^ k : PowerSeries ℚ))⁻¹) := by
  rw [coeff_hilbert_series, dimensionSeries, PowerSeries.coeff_mk]
  exact_mod_cast weightedTuples_upper d

end OMA.S_arxiv_2602_08721

end HilbertUpperAux

section HilbertLowerAux

/-!
# Formal normalization of the Example III WZ summand

The main results are radial_summand_scaled and coeff_summandLog.
-/

open scoped BigOperators

open Finset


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




namespace OMA.FormalExponential

open PowerSeries Finset.HasAntidiagonal
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem coeff_expOf_congr {f g : PowerSeries R} {d : ℕ}
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0)
    (h : ∀ j ≤ d, coeff j f = coeff j g) :
    coeff d (expOf f) = coeff d (expOf g) := by
  have hp (k : ℕ) : ∀ j ≤ d, coeff j (f ^ k) = coeff j (g ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hs := mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega), h ij.2 (by omega)]
  unfold expOf
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  exact finsum_congr fun k => by rw [hp k d le_rfl]

theorem coeff_expOf_monomial {k : ℕ} (hk : k ≠ 0) (a : R) (d : ℕ) :
    coeff d (expOf (monomial k a)) =
      if k ∣ d then a ^ (d / k) * algebraMap ℚ R (1 / (d / k).factorial) else 0 := by
  have hconst : (monomial k a).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (Ne.symm hk)]
  rw [expOf, coeff_subst' (HasSubst.of_constantCoeff_zero' hconst)]
  by_cases hd : k ∣ d
  · obtain ⟨m, hm⟩ := hd
    subst d
    rw [if_pos (dvd_mul_right k m), Nat.mul_div_cancel_left m hk.pos, finsum_eq_single _ m]
    · rw [monomial_pow, mul_comm m k, coeff_monomial_same, coeff_exp, smul_eq_mul, mul_comm]
    · intro j hj
      rw [monomial_pow, coeff_monomial, if_neg]
      · exact smul_zero _
      · intro he
        apply hj
        rw [mul_comm j k] at he
        exact (mul_left_cancel₀ hk he).symm
  · rw [if_neg hd]
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    rw [monomial_pow, coeff_monomial, if_neg]
    · exact smul_zero _
    · intro he
      exact hd ⟨j, he.trans (mul_comm j k)⟩

end OMA.FormalExponential


namespace OMA.FormalExponential

open PowerSeries
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

def expSymbol (weight : ι → ℕ) (slope : ι → R) : PowerSeries (MvPolynomial ι R) :=
  ∏ i : ι, expOf (PowerSeries.monomial (weight i) (MvPolynomial.C (slope i) * MvPolynomial.X i))

private def expFactorScale (slope : ι → R) (i : ι) (m : ℕ) : R :=
  slope i ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ))

omit [Fintype ι] in
private lemma coeff_expSymbol_factor (weight : ι → ℕ) (slope : ι → R) (i : ι)
    (hpos : weight i ≠ 0) (d : ℕ) :
    PowerSeries.coeff d
        (expOf (PowerSeries.monomial (weight i) (MvPolynomial.C (slope i) * MvPolynomial.X i))) =
      if weight i ∣ d then
        MvPolynomial.monomial (Finsupp.single i (d / weight i)) (expFactorScale slope i (d / weight i))
      else 0 := by
  rw [coeff_expOf_monomial hpos]
  split_ifs <;> try rfl
  rw [mul_pow, ← map_pow]
  change (MvPolynomial.C (slope i ^ (d / weight i)) * MvPolynomial.X i ^ (d / weight i)) *
      MvPolynomial.C (algebraMap ℚ R (1 / ((d / weight i).factorial : ℚ))) = _
  rw [mul_right_comm, ← map_mul, MvPolynomial.C_mul_X_pow_eq_monomial]
  rfl

private lemma expSymbol_product_monomial (slope : ι → R) (b : ι →₀ ℕ) :
    (∏ i : ι, MvPolynomial.monomial (Finsupp.single i (b i)) (expFactorScale slope i (b i))) =
      MvPolynomial.monomial b (∏ i : ι, expFactorScale slope i (b i)) := by
  classical
  simp_rw [← MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod]
  symm
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp [(Finsupp.notMem_support_iff.mp hi)]

theorem coeff_expSymbol (weight : ι → ℕ) (slope : ι → R)
    (hpos : ∀ i, weight i ≠ 0) (α : ι →₀ ℕ) (d : ℕ) :
    MvPolynomial.coeff α (PowerSeries.coeff d (expSymbol weight slope)) =
      if (∑ i : ι, weight i * α i) = d then ∏ i : ι, expFactorScale slope i (α i) else 0 := by
  classical
  let target : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => weight i * α i)
  let F (i : ι) : PowerSeries (MvPolynomial ι R) :=
    expOf (PowerSeries.monomial (weight i) (MvPolynomial.C (slope i) * MvPolynomial.X i))
  have hterm (q : ι →₀ ℕ) :
      MvPolynomial.coeff α (∏ i : ι, PowerSeries.coeff (q i) (F i)) =
        if q = target then ∏ i : ι, expFactorScale slope i (α i) else 0 := by
    simp_rw [F, coeff_expSymbol_factor weight slope _ (hpos _)]
    by_cases h : q = target
    · subst q
      rw [if_pos rfl]
      have hr (i : ι) : target i = weight i * α i := rfl
      simp_rw [hr, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (hpos _))]
      rw [expSymbol_product_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
    · rw [if_neg h]
      by_cases hdvd : ∀ i : ι, weight i ∣ q i
      · simp_rw [if_pos (hdvd _)]
        let b : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => q i / weight i)
        change MvPolynomial.coeff α (∏ i : ι,
          MvPolynomial.monomial (Finsupp.single i (b i)) (expFactorScale slope i (b i))) = 0
        rw [expSymbol_product_monomial, MvPolynomial.coeff_monomial, if_neg]
        intro he
        apply h
        ext i
        change q i = weight i * α i
        rw [← he]
        exact (Nat.mul_div_cancel' (hdvd i)).symm
      · push Not at hdvd
        obtain ⟨i, hi⟩ := hdvd
        have hz : (∏ j : ι, (if weight j ∣ q j then
            MvPolynomial.monomial (Finsupp.single j (q j / weight j))
                (expFactorScale slope j (q j / weight j)) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        rw [hz, MvPolynomial.coeff_zero]
  change MvPolynomial.coeff α (PowerSeries.coeff d (∏ i, F i)) = _
  rw [PowerSeries.coeff_prod, MvPolynomial.coeff_sum]
  simp_rw [hterm]
  simp [target, Finset.sum_ite_eq', Finset.mem_finsuppAntidiag]

end OMA.FormalExponential


namespace OMA.FormalExponential

open PowerSeries

variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

theorem map_expOf (f : A →+* B) {g : PowerSeries A} (hg : g.constantCoeff = 0) :
    PowerSeries.map f (expOf g) = expOf (PowerSeries.map f g) := by
  unfold expOf
  have he := PowerSeries.map_subst (h := f) (HasSubst.of_constantCoeff_zero' hg) (PowerSeries.exp A)
  change PowerSeries.map f (PowerSeries.subst g (PowerSeries.exp A)) =
    PowerSeries.subst (PowerSeries.map f g) (PowerSeries.map f (PowerSeries.exp A)) at he
  simpa only [PowerSeries.map_exp] using he

omit [Algebra ℚ A] [Algebra ℚ B] in
theorem map_power_monomial (f : A →+* B) (n : ℕ) (a : A) :
    PowerSeries.map f (PowerSeries.monomial n a) = PowerSeries.monomial n (f a) := by
  ext i
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_monomial]
  split_ifs <;> simp

end OMA.FormalExponential

namespace OMA.FormalExponential

open PowerSeries
open scoped BigOperators

variable {ι A B : Type*} [Fintype ι]
  [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] [IsAddTorsionFree B]

omit [IsAddTorsionFree B] in
private lemma map_expOf_monomial (f : A →+* B) (w : ℕ) (hw : w ≠ 0) (a : A) :
    PowerSeries.map f (expOf (PowerSeries.monomial w a)) =
      expOf (PowerSeries.monomial w (f a)) := by
  have h0 : (PowerSeries.monomial w a).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_monomial, if_neg (Ne.symm hw)]
  exact (map_expOf f h0).trans (congrArg (expOf (R := B)) (map_power_monomial f w a))

theorem map_expSymbol_to_series (f : MvPolynomial ι A →+* B) (w : ι → ℕ) (s : ι → A)
    (hw : ∀ i, w i ≠ 0) :
    PowerSeries.map f (expSymbol w s) =
      expOf (∑ i, PowerSeries.monomial (w i) (f (MvPolynomial.C (s i) * MvPolynomial.X i))) := by
  rw [expSymbol, map_prod, expOf_finset_sum]
  · apply Finset.prod_congr rfl
    intro i _
    exact map_expOf_monomial f (w i) (hw i) _
  · intro i _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_monomial, if_neg (Ne.symm (hw i))]

end OMA.FormalExponential

namespace OMA.S_arxiv_2602_08721

open OMA.RadialSeries OMA.FormalExponential
open scoped BigOperators

def harmonicOrders (d : ℕ) : Finset ℕ := Finset.Icc 1 (max d 5)

abbrev Symbols (d : ℕ) := (↥(harmonicOrders d)) ⊕ (↥(harmonicOrders d))

abbrev IndexPolynomial := Polynomial ℚ
abbrev IndexedParameters := MvPolynomial (Fin 5) IndexPolynomial
abbrev SymbolicPolynomial (d : ℕ) := MvPolynomial (Symbols d) IndexedParameters

def symbolWeight (d : ℕ) (h : Symbols d) : ℕ :=
  Sum.elim Subtype.val Subtype.val h

private lemma symbolWeight_ne_zero (d : ℕ) (h : Symbols d) : symbolWeight d h ≠ 0 := by
  rcases h with j | j <;> exact Nat.ne_of_gt (Finset.mem_Icc.mp j.property).1

def numeratorPower (j : ℕ) : ParameterPolynomial :=
  ∑ ij ∈ pairs, numeratorSlope ij ^ j

def slopeValue (d : ℕ) (h : Symbols d) : ParameterPolynomial :=
  Sum.elim
    (fun j => MvPolynomial.C (logCoefficient j.val) * numeratorPower j.val)
    (fun j => MvPolynomial.C (-logCoefficient j.val) * MvPolynomial.psum (Fin 5) ℚ j.val) h

def symbolSlope (d : ℕ) (h : Symbols d) : IndexedParameters :=
  MvPolynomial.map Polynomial.C (slopeValue d h)

def actualHarmonic (d n : ℕ) (h : Symbols d) : ℚ :=
  Sum.elim (fun j => harmonicScalar j.val (n - 1)) (fun j => harmonicScalar j.val (2 * n)) h

def parameterAt (n : ℕ) : IndexedParameters →+* ParameterPolynomial :=
  MvPolynomial.map (Polynomial.evalRingHom (n : ℚ))

def specialize (d n : ℕ) : SymbolicPolynomial d →+* ParameterPolynomial :=
  MvPolynomial.eval₂Hom (parameterAt n) (fun h => MvPolynomial.C (actualHarmonic d n h))

private lemma parameterAt_slope (d n : ℕ) (h : Symbols d) :
    parameterAt n (symbolSlope d h) = slopeValue d h := by
  unfold parameterAt symbolSlope
  rw [MvPolynomial.map_map]
  have he : (Polynomial.evalRingHom (n : ℚ)).comp Polynomial.C = RingHom.id ℚ := by ext; simp
  rw [he, MvPolynomial.map_id]

noncomputable def truncatedLog (d n : ℕ) : Radial :=
  ∑ h : Symbols d, PowerSeries.monomial (symbolWeight d h)
    (slopeValue d h * MvPolynomial.C (actualHarmonic d n h))

private lemma truncatedLog_constant (d n : ℕ) : (truncatedLog d n).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, truncatedLog, map_sum]
  apply Finset.sum_eq_zero
  intro h _
  simp [PowerSeries.coeff_monomial, Ne.symm (symbolWeight_ne_zero d h)]

theorem specialize_expSymbol (d n : ℕ) :
    PowerSeries.map (specialize d n) (expSymbol (symbolWeight d) (symbolSlope d)) =
      expOf (truncatedLog d n) := by
  have h (i : Symbols d) : specialize d n (MvPolynomial.C (symbolSlope d i) * MvPolynomial.X i) =
      slopeValue d i * MvPolynomial.C (actualHarmonic d n i) := by
    have hC : specialize d n (MvPolynomial.C (symbolSlope d i)) =
        parameterAt n (symbolSlope d i) := MvPolynomial.eval₂Hom_C _ _ _
    have hX : specialize d n (MvPolynomial.X i) =
        MvPolynomial.C (actualHarmonic d n i) := MvPolynomial.eval₂Hom_X' _ _ _
    rw [map_mul, hC, hX, parameterAt_slope]
  have hsum :
      (∑ i : Symbols d, PowerSeries.monomial (symbolWeight d i)
        (specialize d n (MvPolynomial.C (symbolSlope d i) * MvPolynomial.X i))) =
      truncatedLog d n := by
    unfold truncatedLog
    simp_rw [h]
  exact (map_expSymbol_to_series (specialize d n) (symbolWeight d) (symbolSlope d)
    (symbolWeight_ne_zero d)).trans (congrArg (expOf (R := ParameterPolynomial)) hsum)

theorem truncatedLog_coeff (d n k : ℕ) (hk : k ≤ d) :
    PowerSeries.coeff k (truncatedLog d n) = PowerSeries.coeff k (summandLog n) := by
  classical
  rw [coeff_summandLog, truncatedLog, map_sum, Fintype.sum_sum_type]
  by_cases hk0 : k = 0
  · subst k
    simp [PowerSeries.coeff_monomial, Ne.symm (symbolWeight_ne_zero d (Sum.inl _)),
      Ne.symm (symbolWeight_ne_zero d (Sum.inr _)), logCoefficient]
  · have hkMem : k ∈ harmonicOrders d :=
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk.trans (le_max_left _ _)⟩
    let j : ↥(harmonicOrders d) := ⟨k, hkMem⟩
    have coef₁ (u : ↥(harmonicOrders d)) :
        PowerSeries.coeff k (PowerSeries.monomial (symbolWeight d (Sum.inl u))
          (slopeValue d (Sum.inl u) * MvPolynomial.C (actualHarmonic d n (Sum.inl u)))) =
        if u = j then MvPolynomial.C (logCoefficient k * harmonicScalar k (n - 1)) *
          numeratorPower k else 0 := by
      rw [PowerSeries.coeff_monomial]
      by_cases h : u = j
      · subst u
        simp [symbolWeight, j, slopeValue, actualHarmonic, map_mul]
        ring
      · have hv : k ≠ u.val := fun hg => h (Subtype.ext hg.symm)
        simp [symbolWeight, h, hv]
    have coef₂ (u : ↥(harmonicOrders d)) :
        PowerSeries.coeff k (PowerSeries.monomial (symbolWeight d (Sum.inr u))
          (slopeValue d (Sum.inr u) * MvPolynomial.C (actualHarmonic d n (Sum.inr u)))) =
        if u = j then - (MvPolynomial.C (logCoefficient k * harmonicScalar k (2 * n)) *
          MvPolynomial.psum (Fin 5) ℚ k) else 0 := by
      rw [PowerSeries.coeff_monomial]
      by_cases h : u = j
      · subst u
        simp [symbolWeight, j, slopeValue, actualHarmonic, map_mul]
        ring
      · have hv : k ≠ u.val := fun hg => h (Subtype.ext hg.symm)
        simp [symbolWeight, h, hv]
    simp_rw [coef₁, coef₂]
    simp [numeratorPower, MvPolynomial.algebraMap_eq, sub_eq_add_neg]

end OMA.S_arxiv_2602_08721


namespace OMA.S_arxiv_2602_08721

open OMA.RadialSeries OMA.FormalExponential
open scoped BigOperators

private def indexedElementary (k : ℕ) : PowerSeries IndexedParameters :=
  PowerSeries.C (MvPolynomial.esymm (Fin 5) IndexPolynomial k) * PowerSeries.X ^ k

noncomputable def indexedFactor : PowerSeries IndexedParameters :=
  (polynomialTerms.map fun (c, powers) =>
    PowerSeries.C (MvPolynomial.C (Polynomial.C c * Polynomial.X ^ powers 5)) *
      ∏ i : Fin 5, indexedElementary (i.val + 1) ^ powers i.castSucc).sum

private lemma map_indexedElementary (n k : ℕ) :
    PowerSeries.map (parameterAt n) (indexedElementary k) = radial (elementary k) := by
  rw [indexedElementary, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X,
    radial_elementary]
  congr 2
  exact MvPolynomial.map_esymm (Fin 5) IndexPolynomial k _

theorem map_indexedFactor (n : ℕ) :
    PowerSeries.map (parameterAt n) indexedFactor = radial (factorPolynomial n) := by
  unfold indexedFactor factorPolynomial
  simp only [← List.sum_map_hom]
  congr 1
  apply List.map_congr_left
  rintro ⟨c, powers⟩ _
  simp only [Function.comp_def, map_mul, map_pow, map_prod, map_natCast,
    PowerSeries.map_C, map_indexedElementary, radial_C]
  have hC : parameterAt n (MvPolynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
    simp [parameterAt, Polynomial.coe_evalRingHom]
  have hX : parameterAt n (MvPolynomial.C Polynomial.X) = (n : ParameterPolynomial) := by
    simp [parameterAt, Polynomial.coe_evalRingHom]
  rw [hC, hX, map_natCast]

noncomputable def factorAtOrigin : Polynomial ℚ :=
  Polynomial.X ^ 5 * (32 - 160 * Polynomial.X + 205 * Polynomial.X ^ 2)

theorem indexedFactor_const :
    indexedFactor.constantCoeff = MvPolynomial.C factorAtOrigin := by
  have h0 (k : ℕ) (hk : k ≠ 0) : (indexedElementary k).constantCoeff = 0 := by
    simp [indexedElementary, zero_pow hk]
  unfold indexedFactor
  simp only [← List.sum_map_hom]
  simp [Function.comp_def, map_mul, map_pow, h0, Fin.prod_univ_succ,
    polynomialTerms, factorAtOrigin]
  simp only [map_ofNat]
  ring

noncomputable def symbolicSeries (d : ℕ) : PowerSeries (SymbolicPolynomial d) :=
  PowerSeries.map MvPolynomial.C indexedFactor * expSymbol (symbolWeight d) (symbolSlope d)

theorem specialize_symbolicSeries (d n : ℕ) :
    PowerSeries.coeff d (PowerSeries.map (specialize d n) (symbolicSeries d)) =
      PowerSeries.coeff d (radial (factorPolynomial n) * expOf (summandLog n)) := by
  have he : (specialize d n).comp MvPolynomial.C = parameterAt n := by
    apply RingHom.ext
    intro p
    simp [specialize]
  have hm : PowerSeries.map (specialize d n) (PowerSeries.map MvPolynomial.C indexedFactor) =
      PowerSeries.map (parameterAt n) indexedFactor := by
    change ((PowerSeries.map (specialize d n)).comp (PowerSeries.map MvPolynomial.C)) indexedFactor = _
    rw [← PowerSeries.map_comp, he]
  rw [symbolicSeries, map_mul, hm, map_indexedFactor, specialize_expSymbol]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hle : ij.2 ≤ d := by
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    omega
  have hs : (summandLog n).constantCoeff = 0 := by
    simp [summandLog, numeratorLog_constant, denominatorLog_constant]
  rw [coeff_expOf_congr (truncatedLog_constant d n) hs (fun j hj =>
    truncatedLog_coeff d n j (hj.trans hle))]

theorem weighted_coeff_symbolicSeries (d : ℕ) (α : Symbols d →₀ ℕ)
    (h : ∑ i : Symbols d, symbolWeight d i * α i = d) :
    MvPolynomial.coeff α (PowerSeries.coeff d (symbolicSeries d)) =
      MvPolynomial.C factorAtOrigin * ∏ i : Symbols d, expFactorScale (symbolSlope d) i (α i) := by
  classical
  rw [symbolicSeries, PowerSeries.coeff_mul, MvPolynomial.coeff_sum,
    Finset.sum_eq_single (0, d)]
  · rw [PowerSeries.coeff_map, MvPolynomial.coeff_C_mul, coeff_expSymbol _ _
      (symbolWeight_ne_zero d), if_pos h, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      indexedFactor_const]
  · intro ij hij hne
    have hneq : d ≠ ij.2 := by
      intro he
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      apply hne
      apply Prod.ext <;> omega
    rw [PowerSeries.coeff_map, MvPolynomial.coeff_C_mul, coeff_expSymbol _ _
      (symbolWeight_ne_zero d), if_neg (h.trans_ne hneq), mul_zero]
  · simp

end OMA.S_arxiv_2602_08721


namespace OMA.S_arxiv_2602_08721

open Filter OMA.RationalSequences OMA.WZHarmonic
open scoped BigOperators

abbrev SymbolRows (d : ℕ) := MvPolynomial (Symbols d) IndexPolynomial

private def projectParameter (d : ℕ) (m : Fin 5 →₀ ℕ) :
    SymbolicPolynomial d →ₗ[ℚ] SymbolRows d where
  toFun p := AddMonoidAlgebra.ofCoeff
    ((Finsupp.mapRange.linearMap ((MvPolynomial.lcoeff IndexPolynomial m).restrictScalars ℚ))
      (AddMonoidAlgebra.coeff p))
  map_add' p q := by
    apply MvPolynomial.ext
    intro s
    change MvPolynomial.coeff m (MvPolynomial.coeff s (p + q)) =
      MvPolynomial.coeff m (MvPolynomial.coeff s p) + MvPolynomial.coeff m (MvPolynomial.coeff s q)
    simp
  map_smul' a p := by
    apply MvPolynomial.ext
    intro s
    change MvPolynomial.coeff m (MvPolynomial.coeff s (a • p)) =
      a • MvPolynomial.coeff m (MvPolynomial.coeff s p)
    simp [MvPolynomial.coeff_smul]

theorem coeff_projectParameter (d : ℕ) (m : Fin 5 →₀ ℕ) (s : Symbols d →₀ ℕ)
    (f : SymbolicPolynomial d) :
    MvPolynomial.coeff s (projectParameter d m f) =
      MvPolynomial.coeff m (MvPolynomial.coeff s f) := rfl

private lemma projectParameter_monomial (d : ℕ) (m : Fin 5 →₀ ℕ) (s : Symbols d →₀ ℕ)
    (a : IndexedParameters) :
    projectParameter d m (MvPolynomial.monomial s a) =
      MvPolynomial.monomial s (MvPolynomial.coeff m a) := by
  classical
  ext t
  rw [coeff_projectParameter, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

def rowAt (d n : ℕ) : SymbolRows d →+* ℚ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom (n : ℚ)) (actualHarmonic d n)

theorem parameterCoeff_specialize (d n : ℕ) (m : Fin 5 →₀ ℕ) (f : SymbolicPolynomial d) :
    MvPolynomial.coeff m (specialize d n f) = rowAt d n (projectParameter d m f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [projectParameter_monomial]
    unfold specialize rowAt
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial]
    simp only [Finsupp.prod, ← map_pow, ← map_prod]
    rw [mul_comm ((parameterAt n) r), MvPolynomial.coeff_C_mul]
    simp [parameterAt, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom, mul_comm]
  | add f g hf hg =>
    simp [map_add, hf, hg, MvPolynomial.coeff_add]

private def rowSequenceValues (d : ℕ) : SymbolRows d →+* (ℕ → ℚ) where
  toFun h n := rowAt d n h
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

def evaluateGerm (d : ℕ) : SymbolRows d →+* SequenceGerm :=
  (MvPolynomial.eval₂Hom atNat (harmonicFamily (harmonicOrders d))).comp
    (MvPolynomial.map (algebraMap IndexPolynomial (RatFunc ℚ)))

theorem evaluateGerm_injective (d : ℕ) : Function.Injective (evaluateGerm d) := by
  have h0 : 0 ∉ harmonicOrders d := by simp [harmonicOrders]
  exact (harmonic_independent (harmonicOrders d) h0).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective IndexPolynomial (RatFunc ℚ)))

theorem evaluateGerm_is_germ (d : ℕ) (p : SymbolRows d) :
    evaluateGerm d p = ((fun n : ℕ => rowAt d n p) : SequenceGerm) := by
  have he : evaluateGerm d = (Germ.coeRingHom atTop).comp (rowSequenceValues d) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp only [evaluateGerm, RingHom.comp_apply, MvPolynomial.map_C,
        MvPolynomial.eval₂Hom_C, atNat_poly, Germ.coe_coeRingHom]
      change polynomialAtNat q =
        ((fun n : ℕ => rowAt d n (MvPolynomial.C q)) : SequenceGerm)
      have h (n : ℕ) : rowAt d n (MvPolynomial.C q) = q.eval (n : ℚ) :=
        MvPolynomial.eval₂Hom_C _ _ _
      simp_rw [h]
      rfl
    · intro i
      simp only [evaluateGerm, RingHom.comp_apply, MvPolynomial.map_X,
        MvPolynomial.eval₂Hom_X', Germ.coe_coeRingHom]
      change harmonicFamily (harmonicOrders d) i =
        ((fun n : ℕ => rowAt d n (MvPolynomial.X i)) : SequenceGerm)
      have h (n : ℕ) : rowAt d n (MvPolynomial.X i) = actualHarmonic d n i :=
        MvPolynomial.eval₂Hom_X' _ _ _
      simp_rw [h]
      cases i <;> rfl
  exact RingHom.congr_fun he p

end OMA.S_arxiv_2602_08721


namespace OMA.S_arxiv_2602_08721

open Filter OMA.RationalSequences OMA.RadialSeries OMA.FormalExponential
open scoped BigOperators

def numeratorScale (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n - 1) * (((n - 1).factorial : ℕ) : ℚ) ^ 10

def denominatorScale (n : ℕ) : ℚ :=
  (((2 * n).factorial : ℕ) : ℚ) ^ 5

private lemma numeratorScale_ne_zero (n : ℕ) : numeratorScale n ≠ 0 := by
  unfold numeratorScale
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero (n - 1)))

private def normSequence : (ℕ → ℚ) →ₗ[ℚ] SequenceGerm where
  toFun f := (fun n : ℕ => denominatorScale n / numeratorScale n * f (n - 1) : ℕ → ℚ)
  map_add' f g := by
    exact congrArg Germ.ofFun (funext fun n => by simp [mul_add])
  map_smul' r f := by
    exact congrArg Germ.ofFun (funext fun n => by simp [smul_eq_mul, mul_left_comm])

noncomputable def evaluateLinear (d : ℕ) : SymbolRows d →ₗ[ℚ] SequenceGerm where
  toFun := evaluateGerm d
  map_add' := map_add _
  map_smul' r p := by
    rw [evaluateGerm_is_germ, evaluateGerm_is_germ]
    exact congrArg Germ.ofFun (funext fun n => by
      have hc : rowAt d n (MvPolynomial.C (Polynomial.C r)) = r := by
        simp [rowAt, Polynomial.coe_evalRingHom]
      simp [Algebra.smul_def, map_mul, hc])

private lemma radial_normalized_coeff (d n : ℕ) (m : Fin 5 →₀ ℕ) (hm : m.degree = d) :
    MvPolynomial.coeff m (PowerSeries.coeff d
      (radial (factorPolynomial n) * expOf (summandLog n))) =
      denominatorScale n / numeratorScale n * MvPowerSeries.coeff m (summand n) := by
  have hmC (a : ℚ) :
      PowerSeries.C (MvPolynomial.C (σ := Fin 5) a) = algebraMap ℚ Radial a := by
    rw [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  have hD : algebraMap ℚ Radial (denominatorScale n) = ((2 * n).factorial : Radial) ^ 5 := by
    simp [denominatorScale]
  have hN : algebraMap ℚ Radial (numeratorScale n) =
      (-1 : Radial) ^ (n - 1) * ((n - 1).factorial : Radial) ^ 10 := by
    simp [numeratorScale]
  have h : PowerSeries.C (MvPolynomial.C (denominatorScale n)) * radial (summand n) =
    PowerSeries.C (MvPolynomial.C (numeratorScale n)) *
      (radial (factorPolynomial n) * expOf (summandLog n)) := by
    rw [hmC, hmC, hD, hN, mul_comm (((2 * n).factorial : Radial) ^ 5),
      radial_summand_scaled, mul_assoc]
  have he := congrArg (fun f : Radial => MvPolynomial.coeff m (PowerSeries.coeff d f)) h
  simp only [PowerSeries.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_radial, if_pos hm] at he
  have hn := numeratorScale_ne_zero n
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  rw [mul_comm _ (numeratorScale n)]
  exact he.symm

noncomputable def symbolicRow (d : ℕ) (m : Fin 5 →₀ ℕ) : SymbolRows d :=
  projectParameter d m (PowerSeries.coeff d (symbolicSeries d))

theorem symbolicRow_evaluates (d : ℕ) (m : Fin 5 →₀ ℕ) (hm : m.degree = d) :
    evaluateLinear d (symbolicRow d m) =
      normSequence (fun n => MvPowerSeries.coeff m (summand (n + 1))) := by
  change evaluateGerm d (symbolicRow d m) = _
  rw [evaluateGerm_is_germ]
  apply Germ.coe_eq.mpr
  refine eventually_atTop.mpr ⟨1, ?_⟩
  intro n hn
  have hplus : n - 1 + 1 = n := by omega
  change rowAt d n (projectParameter d m (PowerSeries.coeff d (symbolicSeries d))) =
    denominatorScale n / numeratorScale n * MvPowerSeries.coeff m (summand (n - 1 + 1))
  rw [hplus, ← parameterCoeff_specialize, ← PowerSeries.coeff_map, specialize_symbolicSeries]
  exact radial_normalized_coeff d n m hm

end OMA.S_arxiv_2602_08721


namespace OMA.S_arxiv_2602_08721

open OMA.FormalExponential OMA.FivePowerSums OMA.CoefficientRank
open scoped BigOperators

noncomputable def gapExponents (d : ℕ) (w : weightedTuples d) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (w.val i).val)

private lemma gapExponents_injective (d : ℕ) : Function.Injective (gapExponents d) := by
  intro w z h
  apply Subtype.ext
  funext i
  exact Fin.ext (congrArg (fun t : Fin 5 →₀ ℕ => t i) h)

private lemma gapExponents_weight (d : ℕ) (w : weightedTuples d) :
    (∑ i : Fin 5, (i.val + 1) * gapExponents d w i) = d := w.property

private def rightSymbol (d : ℕ) : Fin 5 ↪ Symbols d where
  toFun i := Sum.inr ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega,
    (Nat.succ_le_of_lt i.isLt).trans (le_max_right _ _)⟩⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hv : i.val + 1 = j.val + 1 :=
      congrArg (fun t : ↥(harmonicOrders d) => t.val) (Sum.inr.inj h)
    exact Nat.add_right_cancel hv

private def witnessPowers (d : ℕ) (w : weightedTuples d) : Symbols d →₀ ℕ :=
  (gapExponents d w).embDomain (rightSymbol d)

private lemma witnessPowers_weight (d : ℕ) (w : weightedTuples d) :
    (∑ i : Symbols d, symbolWeight d i * witnessPowers d w i) = d := by
  calc
    _ = (witnessPowers d w).sum (fun i a => symbolWeight d i * a) :=
      (Finsupp.sum_fintype _ _ (fun _ => mul_zero _)).symm
    _ = (gapExponents d w).sum (fun i a => (i.val + 1) * a) := by
      rw [witnessPowers, Finsupp.sum_embDomain]
      rfl
    _ = d := by rw [Finsupp.sum_fintype _ _ (fun _ => mul_zero _), gapExponents_weight]

private def columnScalarFactor (i : Fin 5) (m : ℕ) : ℚ :=
  (-logCoefficient (i.val + 1)) ^ m * (1 / (m.factorial : ℚ))

private noncomputable def columnScalar (d : ℕ) (w : weightedTuples d) : ℚ :=
  77 * ∏ i : Fin 5, columnScalarFactor i (gapExponents d w i)

private lemma columnScalar_ne_zero (d : ℕ) (w : weightedTuples d) :
    columnScalar d w ≠ 0 := by
  have hlog (i : Fin 5) : logCoefficient (i.val + 1) ≠ 0 := by
    rw [logCoefficient, if_neg (Nat.succ_ne_zero _)]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  unfold columnScalar
  apply mul_ne_zero (by norm_num)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold columnScalarFactor
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (hlog i)))
    (div_ne_zero one_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (gapExponents d w i)))

private lemma project_symbol_factor (d : ℕ) (i : Fin 5) (m : ℕ) :
    parameterAt 1 (expFactorScale (symbolSlope d) (rightSymbol d i) m) =
      MvPolynomial.C (columnScalarFactor i m) * MvPolynomial.psum (Fin 5) ℚ (i.val + 1) ^ m := by
  unfold expFactorScale columnScalarFactor
  rw [map_mul, map_pow, parameterAt_slope, RingHom.map_rat_algebraMap]
  change (MvPolynomial.C (-logCoefficient (i.val + 1)) *
      MvPolynomial.psum (Fin 5) ℚ (i.val + 1)) ^ m *
      MvPolynomial.C (1 / (m.factorial : ℚ)) = _
  rw [mul_pow, ← map_pow, mul_right_comm, ← map_mul]

private lemma readColumn_polynomial (d : ℕ) (w : weightedTuples d) :
    parameterAt 1 (MvPolynomial.coeff (witnessPowers d w) (PowerSeries.coeff d (symbolicSeries d))) =
      MvPolynomial.C (columnScalar d w) * powerMonomial (gapExponents d w) := by
  rw [weighted_coeff_symbolicSeries _ _ (witnessPowers_weight d w), map_mul]
  have h0 : parameterAt 1 (MvPolynomial.C factorAtOrigin) =
      MvPolynomial.C (77 : ℚ) := by
    norm_num [parameterAt, Polynomial.coe_evalRingHom, factorAtOrigin]
    rw [← map_sub, ← map_add]
    norm_num
  rw [h0]
  have hprod :
      (∏ h : Symbols d, expFactorScale (symbolSlope d) h (witnessPowers d w h)) =
      ∏ i : Fin 5, expFactorScale (symbolSlope d) (rightSymbol d i) (gapExponents d w i) := by
    calc
      _ = (witnessPowers d w).prod (expFactorScale (symbolSlope d)) :=
        (Finsupp.prod_fintype _ _ (fun _ => by simp [expFactorScale])).symm
      _ = (gapExponents d w).prod (fun i a => expFactorScale (symbolSlope d) (rightSymbol d i) a) := by
        rw [witnessPowers, Finsupp.prod_embDomain]
      _ = _ := Finsupp.prod_fintype _ _ (fun _ => by simp [expFactorScale])
  rw [hprod, map_prod]
  simp_rw [project_symbol_factor]
  rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← map_mul]
  rfl

private def readColumn (d : ℕ) : SymbolRows d →ₗ[ℚ] (weightedTuples d → ℚ) :=
  LinearMap.pi fun w => (Polynomial.leval (1 : ℚ)).comp
    ((MvPolynomial.lcoeff IndexPolynomial (witnessPowers d w)).restrictScalars ℚ)

private lemma readColumn_value (d : ℕ) (m : DegreePowers d) (w : weightedTuples d) :
    readColumn d (symbolicRow d m.val) w =
      columnScalar d w * (powerMonomial (gapExponents d w)).coeff m.val := by
  change Polynomial.eval 1
      (MvPolynomial.coeff (witnessPowers d w)
        (projectParameter d m.val (PowerSeries.coeff d (symbolicSeries d)))) = _
  rw [coeff_projectParameter, ← Polynomial.coe_evalRingHom, ← MvPolynomial.coeff_map]
  change (parameterAt 1 (MvPolynomial.coeff (witnessPowers d w)
    (PowerSeries.coeff d (symbolicSeries d)))).coeff m.val = _
  rw [readColumn_polynomial, MvPolynomial.coeff_C_mul]

theorem weightedTuples_lower (d : ℕ) :
    Fintype.card (weightedTuples d) ≤ Module.finrank ℚ (coefficientSpace d) := by
  classical
  let rows (m : DegreePowers d) := symbolicRow d m.val
  have hi : LinearIndependent ℚ (fun w : weightedTuples d => fun m : DegreePowers d =>
      readColumn d (rows m) w) := by
    have h := (powerMonomial_coeff_independent d (gapExponents d) (gapExponents_injective d)
      (gapExponents_weight d)).units_smul (fun w => Units.mk0 (columnScalar d w) (columnScalar_ne_zero d w))
    have hfamily :
        (fun w : weightedTuples d => fun m : DegreePowers d => readColumn d (rows m) w) =
        (fun w => Units.mk0 (columnScalar d w) (columnScalar_ne_zero d w)) •
          (fun w m => MvPolynomial.coeff m.val (powerMonomial (gapExponents d w))) := by
      funext w m
      change readColumn d (symbolicRow d m.val) w =
        (Units.mk0 (columnScalar d w) (columnScalar_ne_zero d w)) •
          MvPolynomial.coeff m.val (powerMonomial (gapExponents d w))
      rw [readColumn_value, Units.smul_def, Units.val_mk0, smul_eq_mul]
    rw [hfamily]
    exact h
  have hsymbolic := span_finrank_ge_of_columns rows (readColumn d) hi
  have hfinite : Module.Finite ℚ (coefficientSpace d) := by
    apply Module.Finite.span_of_finite
    have he : {f : ℕ → ℚ | ∃ p : Fin 5 →₀ ℕ, p.degree = d ∧
      f = fun n => MvPowerSeries.coeff p (summand (n + 1))} =
      Set.range (fun p : DegreePowers d => fun n => MvPowerSeries.coeff p.val (summand (n + 1))) := by
      ext f
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨p.val, p.property, rfl⟩
    rw [he]
    exact Set.finite_range _
  let normOnSpace := normSequence.domRestrict (coefficientSpace d)
  have : Module.Finite ℚ (LinearMap.range normOnSpace) :=
    Module.Finite.range normOnSpace
  have hmap (m : DegreePowers d) : evaluateLinear d (rows m) ∈ LinearMap.range normOnSpace := by
    let f := fun n => MvPowerSeries.coeff m.val (summand (n + 1))
    have hf : f ∈ coefficientSpace d := Submodule.subset_span ⟨m.val, m.property, rfl⟩
    exact ⟨⟨f, hf⟩, (symbolicRow_evaluates d m.val m.property).symm⟩
  have hinj : Function.Injective (evaluateLinear d) := evaluateGerm_injective d
  exact hsymbolic.trans ((span_finrank_le_image_container rows (evaluateLinear d) hinj _ hmap).trans
    (LinearMap.finrank_range_le normOnSpace))

theorem proof_of_conjecture : type_of% @OMA.S_arxiv_2602_08721.main := by
  ext d
  apply le_antisymm (dimensionSeries_le_coeff d)
  rw [coeff_hilbert_series, dimensionSeries, PowerSeries.coeff_mk]
  exact_mod_cast weightedTuples_lower d

end OMA.S_arxiv_2602_08721

end HilbertLowerAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08721.main := by
  exact OMA.S_arxiv_2602_08721.proof_of_conjecture
