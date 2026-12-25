import OMAReductions.R_oeis_a351538_R2_H2_R1

/-!
A sharp lower bound for A351538 terms with three or more odd prime factors.
Two exponent-one odd primes make the divisor sum divisible by four.
A single exponent-one prime must be at least thirteen. All other odd prime
powers contribute at least their squares.
-/

-- Credit: @kumagi
namespace ThreeOddFactors351538

open Finset OMA.S_oeis_a351538

theorem pair_dvd {s : Finset ℕ} (f : ℕ → ℕ) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    f a * f b ∣ ∏ i ∈ s, f i := by
  rw [← mul_prod_erase s f ha]
  exact Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm,hb⟩))

theorem lower (k : ℕ) (h : InSeq k) (hc : 3 ≤ (k/2).primeFactors.card) : 5850 ≤ k := by
  obtain ⟨hk, hs, hv⟩ := h
  let m := k/2
  change 3 ≤ m.primeFactors.card at hc
  have hm : m ≠ 0 := by unfold m; omega
  have hodd : Odd m := Nat.odd_iff.mpr (by unfold m; omega)
  have hh : k = 2*m := by unfold m; omega
  have hn : sigma k ≠ 0 := by omega
  have h9 : ¬ 9 ∣ sigma k := by
    intro hd
    have le := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp
      (show 3^2 ∣ sigma k from hd)
    omega
  let F := fun p : ℕ => ∑ i ∈ range (m.factorization p + 1), p ^ i
  have se : sigma k = 3 * ∏ p ∈ m.primeFactors, F p := by
    have ht : ArithmeticFunction.sigma 1 2 = 3 := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors Nat.prime_two]
    unfold sigma
    rw [hh, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (Nat.coprime_two_left.mpr hodd), ht,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm]
    simp only [F, mul_one]
  have h4 : ¬4 ∣ ∏ p ∈ m.primeFactors, F p := by omega
  have h3 : ¬3 ∣ ∏ p ∈ m.primeFactors, F p := by omega
  have info (p : ℕ) (hp : p ∈ m.primeFactors) : 3 ≤ p ∧ p % 2 = 1 ∧ 1 ≤ m.factorization p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    have odd := Nat.odd_iff.mp (hodd.of_dvd_nat dvd)
    have := prime.two_le
    exact ⟨by omega, odd, prime.factorization_pos_of_dvd hm dvd⟩
  have first (p : ℕ) (e : m.factorization p = 1) : F p = p+1 := by
    simp [F, e, Finset.sum_range_succ, add_comm]
  have choose : ∃ p ∈ m.primeFactors, 13 ≤ p ^ m.factorization p ∧
      ∀ q ∈ m.primeFactors, q ≠ p → 2 ≤ m.factorization q := by
    by_cases existsOne : ∃ p ∈ m.primeFactors, m.factorization p = 1
    · obtain ⟨p,hp,ep⟩ := existsOne
      obtain ⟨lp,op,_⟩ := info p hp
      have d := dvd_prod_of_mem F hp
      rw [first p ep] at d
      have na : ¬ 4 ∣ p+1 := fun e => h4 (e.trans d)
      have nb : ¬ 3 ∣ p+1 := fun e => h3 (e.trans d)
      have bp : 13 ≤ p := by
        by_contra! hlt
        have small : ∀ i : Fin 13, i.val.Prime → 3 ≤ i.val →
            4 ∣ i.val+1 ∨ 3 ∣ i.val+1 := by decide
        exact (small ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors hp) lp).elim na nb
      refine ⟨p,hp,by rw [ep,pow_one]; exact bp,?_⟩
      intro q hq ne
      obtain ⟨_,oq,eq⟩ := info q hq
      by_contra! hlt
      have both := pair_dvd F hp hq ne.symm
      rw [first p ep, first q (by omega)] at both
      exact h4 (dvd_trans (Nat.mul_dvd_mul (by omega : 2 ∣ p+1) (by omega : 2 ∣ q+1)) both)
    · push Not at existsOne
      obtain ⟨p,hp,ne⟩ := Finset.exists_mem_ne (show 1 < m.primeFactors.card by omega) 3
      have all (q : ℕ) (hq : q ∈ m.primeFactors) : 2 ≤ m.factorization q := by
        have := info q hq
        have := existsOne q hq
        omega
      obtain ⟨lp,op,_⟩ := info p hp
      refine ⟨p,hp,?_,fun q hq _ => all q hq⟩
      exact le_trans (show 13 ≤ 4^2 by decide)
        ((Nat.pow_le_pow_left (show 4 ≤ p by omega) 2).trans
          (Nat.pow_le_pow_right (by omega) (all p hp)))
  obtain ⟨p,hp,lp,rest⟩ := choose
  have many : 1 < (m.primeFactors.erase p).card := by rw [card_erase_of_mem hp]; omega
  obtain ⟨q,hq,r,hr,neq⟩ := Finset.one_lt_card.mp many
  obtain ⟨nq,mq⟩ := mem_erase.mp hq
  obtain ⟨nr,mr⟩ := mem_erase.mp hr
  obtain ⟨lq,oq,_⟩ := info q mq
  obtain ⟨lr,orr,_⟩ := info r mr
  have pair : 15 ≤ q*r := by
    rcases lt_or_gt_of_ne neq with hlt|hlt
    · exact Nat.mul_le_mul lq (show 5 ≤ r by omega)
    · exact Nat.mul_le_mul (show 5 ≤ q by omega) lr
  have D : p ^ m.factorization p * (q ^ m.factorization q * r ^ m.factorization r) ∣ m := by
    have prod := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization, ← mul_prod_erase _ _ hp] at prod
    exact dvd_trans (Nat.mul_dvd_mul_left (p ^ m.factorization p)
      (pair_dvd (fun t => t ^ m.factorization t) hq hr neq)) (dvd_of_eq prod)
  have mul : 15^2 ≤ q ^ m.factorization q * r ^ m.factorization r := by
    have hpow := Nat.pow_le_pow_left pair 2
    rw [mul_pow] at hpow
    exact hpow.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (rest q mq nq))
      (Nat.pow_le_pow_right (by omega) (rest r mr nr)))
  have bound : 2925 ≤ m := (Nat.mul_le_mul lp mul).trans (Nat.le_of_dvd (by omega) D)
  omega

theorem attained : InSeq 5850 ∧ 3 ≤ (5850 / 2 : ℕ).primeFactors.card := by
  have e : sigma 5850 = 16926 := by
    unfold sigma
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide : 5850 ≠ 0)]
    decide +kernel
  unfold InSeq
  rw [e]
  decide +kernel

end ThreeOddFactors351538

theorem OMA.solution : OMA.R_oeis_a351538_R2_H2_R1.H1 := by
  intro k hk h hc
  have := ThreeOddFactors351538.lower k h hc
  omega
