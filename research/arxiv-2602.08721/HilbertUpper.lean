import OMAStatements.S_arxiv_2602_08721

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
