import Mathlib

namespace A248197

noncomputable def p (n : ℕ) := Nat.nth Nat.Prime (n-1)
noncomputable def q (n : ℕ) := p (p n)

theorem prime_p (n : ℕ) : (p n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem prime_q (n : ℕ) : (q n).Prime := prime_p _

theorem p_lt_p {m n : ℕ} (hm : 0 < m) (h : m < n) : p m < p n := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

theorem q_lt_q {m n : ℕ} (hm : 0 < m) (h : m < n) : q m < q n :=
  p_lt_p (prime_p m).pos (p_lt_p hm h)

theorem index_lt_p {n : ℕ} (hn : 0 < n) : n < p n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => norm_num [p, Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have hp : p (k+1) < p (k+2) := p_lt_p (by omega) (by omega)
    exact (Nat.succ_le_of_lt ih).trans_lt hp

/-- A repeated argument gives a witness only at n = 1. -/
theorem diagonal {n : ℕ} (hn : 0 < n) : n+n ∣ q n+q n ↔ n = 1 := by
  simp only [← two_mul, mul_dvd_mul_iff_left (show (2 : ℕ) ≠ 0 by decide)]
  rcases Nat.dvd_prime (prime_q n) with ⟨forward,backward⟩
  constructor
  · intro h
    rcases forward h with h | h
    · exact h
    · have hq : n < q n := (index_lt_p hn).trans (index_lt_p (prime_p _).pos)
      omega
  · rintro rfl
    exact one_dvd _

/-- For distinct arguments a solution modulus contains neither double prime. -/
theorem modulus_coprime_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hne : m ≠ n)
    (hd : m+n ∣ q m+q n) : Nat.Coprime (q m) (m+n) := by
  apply (prime_q m).coprime_iff_not_dvd.mpr
  intro h
  have hdiv : q m ∣ q n := (Nat.dvd_add_right (Nat.dvd_refl (q m))).mp (h.trans hd)
  have he : q m = q n := (Nat.prime_dvd_prime_iff_eq (prime_q m) (prime_q n)).mp hdiv
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (q_lt_q hm hlt).ne he
  · exact (q_lt_q hn hlt).ne he.symm

end A248197

#print axioms A248197.diagonal
#print axioms A248197.modulus_coprime_left
