import Mathlib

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

noncomputable section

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

noncomputable section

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

noncomputable section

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
