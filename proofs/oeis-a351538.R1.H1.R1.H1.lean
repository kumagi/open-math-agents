import OMAReductions.R_oeis_a351538_R1_H1_R1

/-!
A short list of prime witnesses covers the composite odd parts through
k = 20000. The parent reduction supplies the prime-power case as well as
the description of divisors of the shifted-prime product.
-/

-- Credit: @kumagi. Uses the lemmas of @Value-DD in R1.
namespace ShiftWitness351538

open OMA.S_oeis_a351538 OMA.R_oeis_a351538_R1 Finset

theorem witness {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : p ≠ 2)
    (rank : Nat.count Nat.Prime p = Nat.count Nat.Prime q + 1)
    (hs : sigma k ≠ 0) (hd : p ∣ sigma k) (hprev : ¬ q ∣ k) (hself : ¬ p ∣ k) :
    A351555 k ≠ 0 := by
  have hshift : ¬ p ∣ A003961 k := by
    intro h
    obtain ⟨t, ht, he⟩ := dvd_A003961 hp h
    have hidx : Nat.count Nat.Prime p = Nat.count Nat.Prime t + 1 :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
        ((Nat.nth_count hp).trans he)
    have eq : Nat.count Nat.Prime q = Nat.count Nat.Prime t := by omega
    have same : q = t :=
      (Nat.nth_count hq).symm.trans ((congrArg (Nat.nth Nat.Prime) eq).trans
        (Nat.nth_count (Nat.prime_of_mem_primeFactors ht)))
    exact hprev (same ▸ Nat.dvd_of_mem_primeFactors ht)
  have hdiff : k.factorization p ≠ (sigma k).factorization p := by
    rw [Nat.factorization_eq_zero_of_not_dvd hself]
    exact (hp.factorization_pos_of_dvd hs hd).ne
  exact card_ne_zero.mpr ⟨p, mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, hs⟩, odd, hshift, hdiff⟩⟩

/-- A prime factor of k occurring to odd exponent supplies a witness
whenever its successor as an integer has an odd prime divisor p and
both p and the preceding prime q are absent from k. -/
theorem odd_exponent {k t p q : ℕ} (he : Odd (k.factorization t))
    (hp : p.Prime) (hq : q.Prime) (odd : p ≠ 2)
    (rank : Nat.count Nat.Prime p = Nat.count Nat.Prime q + 1)
    (hd : p ∣ t+1) (hprev : ¬ q ∣ k) (hself : ¬ p ∣ k) : A351555 k ≠ 0 := by
  have hk : k ≠ 0 := by intro e; exact hself (e.symm ▸ dvd_zero p)
  have htmem : t ∈ k.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    obtain ⟨j,hj⟩ := he
    omega
  apply witness hp hq odd rank (ArithmeticFunction.sigma_pos 1 k hk).ne' _ hprev hself
  unfold sigma
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ htmem)
  simp only [mul_one]
  obtain ⟨j,hj⟩ := he
  rw [show k.factorization t + 1 = 2 * (j+1) by omega]
  exact hd.trans (succ_dvd_geom t (j+1))

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

theorem square_hit (m : ℕ) (hm : 0 < m) (hb : m < 10000) (hs : ¬ Squarefree m) :
    smallPrimes.any (fun p => m % (p*p) == 0) = true := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p, hp, hd⟩ := hs
  have hle := Nat.le_of_dvd hm hd
  have hlt : p < 100 := by nlinarith
  have hlist : ∀ j : Fin 100, j.val.Prime → j.val ∈ smallPrimes := by decide +kernel
  exact List.any_eq_true.mpr ⟨p, hlist ⟨p,hlt⟩ hp, beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩

def val (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, ∑ i ∈ range (k.primeFactorsList.count p + 1), p ^ (i * 1)

theorem val_eq (k : ℕ) (hk : k ≠ 0) : val k = sigma k := by
  unfold val sigma
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
  simp only [Nat.primeFactorsList_count_eq]

def test (i : ℕ) : Prop :=
  let m := 2*i+1
  let k := 2*m
  let v := 3 * val m
  smallPrimes.any (fun p => m % (p*p) == 0) = true → v % 4 ≠ 2 ∨ 9 ∣ v ∨
    (7 ∣ v ∧ ¬5 ∣ k ∧ ¬7 ∣ k) ∨
    (11 ∣ v ∧ ¬7 ∣ k ∧ ¬11 ∣ k) ∨
    (13 ∣ v ∧ ¬11 ∣ k ∧ ¬13 ∣ k) ∨
    (31 ∣ v ∧ ¬29 ∣ k ∧ ¬31 ∣ k)

instance (i : ℕ) : Decidable (test i) := by unfold test; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem sieve (i : ℕ) (hi : i < 5000) : test i := by
  have blocks (b : Fin 100) : ∀ j : Fin 50, test (50*b.val + j.val) := by
    fin_cases b <;> decide +kernel
  have h := blocks ⟨i/50, by omega⟩ ⟨i%50, by omega⟩
  change test (50*(i/50) + i%50) at h
  rwa [Nat.div_add_mod] at h

theorem window (k : ℕ) (hk : k ≤ 20000) (seq : InSeq k) : A351555 k ≠ 0 := by
  obtain ⟨hk4, hs4, hs3⟩ := seq
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 5000 ∧ k = 2*(2*i+1) :=
    ⟨k/4, by omega, by omega⟩
  let m := 2*i+1
  have hs : sigma (2*m) ≠ 0 := by change sigma (2*m) % 4 = 2 at hs4; omega
  have ho : Odd m := ⟨i, by unfold m; omega⟩
  have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr ho
  have ht : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]
  have he : ArithmeticFunction.sigma 1 (2*m) = 3 * ArithmeticFunction.sigma 1 m := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, ht]
  by_cases sc : m.primeFactors.card < 2
  · have hone : m.primeFactors.card = 1 := by
      by_contra hno
      have e : m.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [Nat.primeFactors_eq_empty] at e
      have h1 : m = 1 := by unfold m at *; omega
      change ArithmeticFunction.sigma 1 (2*m) % 4 = 2 at hs4
      rw [h1, mul_one, ht] at hs4
      exact (by decide : 3 % 4 ≠ 2) hs4
    obtain ⟨p, j, hp, hj, heq⟩ := (isPrimePow_nat_iff m).mp
      (isPrimePow_iff_card_primeFactors_eq_one.mpr hone)
    have hpo : Odd p := (show Odd (p^j) by rwa [heq]).of_dvd_nat (dvd_pow_self p hj.ne')
    change A351555 (2*m) ≠ 0
    change ArithmeticFunction.sigma 1 (2*m) % 4 = 2 at hs4
    change (ArithmeticFunction.sigma 1 (2*m)).factorization 3 = 1 at hs3
    rw [← heq] at he hs4 hs3 ⊢
    exact prime_pow_case p j hp hpo he hs4 hs3
  have ns : ¬Squarefree m := by
    intro h
    have hd := four_dvd_sigma_sqfree m h ho (by omega)
    change ArithmeticFunction.sigma 1 (2*m) % 4 = 2 at hs4
    omega
  have h := sieve i hi (square_hit m (by unfold m; omega) (by unfold m; omega) ns)
  have hv : 3 * val (2*i+1) = sigma (2*m) := by
    rw [val_eq _ (by omega)]
    exact he.symm
  rw [hv] at h
  rcases h with he | hd | ⟨hd, h5, h7⟩ | ⟨hd, h7, h11⟩ | ⟨hd, h11, h13⟩ | ⟨hd, h29, h31⟩
  · exact (he hs4).elim
  · have ht := (Nat.prime_three.pow_dvd_iff_le_factorization hs).mp
      (show 3^2 ∣ sigma (2*m) from hd)
    rw [show (sigma (2*m)).factorization 3 = 1 from hs3] at ht
    omega
  · exact witness (by decide : Nat.Prime 7) (by decide : Nat.Prime 5)
      (by decide) (by decide) hs hd h5 h7
  · exact witness (by decide : Nat.Prime 11) (by decide : Nat.Prime 7)
      (by decide) (by decide) hs hd h7 h11
  · exact witness (by decide : Nat.Prime 13) (by decide : Nat.Prime 11)
      (by decide) (by decide) hs hd h11 h13
  · exact witness (by decide : Nat.Prime 31) (by decide : Nat.Prime 29)
      (by decide) (by decide) hs hd h29 h31

end ShiftWitness351538

theorem OMA.solution : OMA.R_oeis_a351538_R1_H1_R1.H1 := by
  intro k hk seq _ _ _
  exact ShiftWitness351538.window k (by omega) seq
