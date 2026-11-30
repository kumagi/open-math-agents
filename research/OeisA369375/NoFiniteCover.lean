import OMAReductions.R_oeis_a369375_R1

set_option autoImplicit false

namespace A369375

open OMA.S_oeis_a369375

private theorem gap_eq_int {n u : ℕ} :
    (D n (2^n*(u+1)-1) : ℤ) =
      2^(2^n-1+2^n*u)+1-2^(2^n-1) := by
  have hm : 2^n*(u+1)-1 = 2^n-1+2^n*u := by
    rw [Nat.mul_succ]
    have := Nat.two_pow_pos n
    omega
  have hle : (2 : ℤ)^(2^n-1) ≤ 2^(2^n-1+2^n*u) :=
    pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)
  rw [hm, D, Int.natCast_natAbs, abs_of_nonpos (by omega)]
  ring

/-- A prime \(p\) cannot divide the gap when \(p-1\) divides \(k-1\). -/
theorem gap_modEq_one_of_dvd {n p u : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p-1 ∣ u) :
    D n (2^n*(u+1)-1) ≡ 1 [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (gap_eq_int (n := n) (u := u))
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_pow,
    Int.cast_ofNat, Nat.cast_one] at h ⊢
  rw [h]
  by_cases h2 : p = 2
  · subst p
    have hn' : 1 < 2^n := by
      exact (by decide : 1 < 2^1).trans_le (Nat.pow_le_pow_right (by decide) hn)
    have hpow : 2^n-1 ≠ 0 := by omega
    have hz : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
    rw [hz, zero_pow (by omega : 2^n-1+2^n*u ≠ 0), zero_pow hpow, zero_add, sub_zero]
  · have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      exact h2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hp.ne_one)
    obtain ⟨c,hc⟩ := dvd_mul_of_dvd_right hd (2^n)
    have hz : (2 : ZMod p)^(2^n*u) = 1 := by
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow]
    rw [pow_add, hz, mul_one]
    ring

/-- Arbitrarily large residual multipliers avoid all primes up to any prescribed bound. -/
theorem avoid_bounded_primes (n B K : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ k % 3 = 1 ∧
      ∀ p ≤ B, p.Prime → D n (2^n*k-1) ≡ 1 [MOD p] := by
  let u := (B+3).factorial*(K+1)
  have hu : K < u := by
    have hpos := Nat.factorial_pos (B+3)
    calc
      K < K+1 := Nat.lt_succ_self _
      _ = 1*(K+1) := (one_mul _).symm
      _ ≤ u := Nat.mul_le_mul_right _ (by omega)
  have h3 : 3 ∣ u :=
    (Nat.dvd_factorial (by decide : 0 < 3) (show 3 ≤ B+3 by omega)).trans (dvd_mul_right _ _)
  refine ⟨u+1, by omega, by omega, by obtain ⟨_, hw⟩ := h3; omega, ?_⟩
  intro p hpB hp
  have hp2 := hp.two_le
  have hd : p-1 ∣ u :=
    (Nat.dvd_factorial (show 0 < p-1 by omega) (show p-1 ≤ B+3 by omega)).trans
      (dvd_mul_right _ _)
  exact gap_modEq_one_of_dvd hn hp hd

/-- No finite set of primes can cover every residual multiplier in the even step. -/
theorem no_finite_prime_cover (n : ℕ) (hn : 5 < n) (primes : Finset ℕ)
    (hp : ∀ p ∈ primes, p.Prime) :
    ∃ k : ℕ, 2 ≤ k ∧ k % 3 ≠ 0 ∧ ∀ p ∈ primes, ¬ p ∣ D n (2^n*k-1) := by
  obtain ⟨k, _, hk, hk3, hd⟩ :=
    avoid_bounded_primes n (primes.sup id) 2 (by omega)
  refine ⟨k,hk,by omega,?_⟩
  intro p hmem hdvd
  have hp' := hp p hmem
  have hle : p ≤ primes.sup id := Finset.le_sup (f := id) hmem
  have hz := (Nat.modEq_zero_iff_dvd.mpr hdvd).symm.trans (hd p hle hp')
  exact hp'.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hz.symm)

/-- For each fixed index, new prime divisors occur above every finite bound. -/
theorem exists_large_prime_divisor (n B : ℕ) (hn : 0 < n) :
    ∃ k p : ℕ, 2 ≤ k ∧ k % 3 = 1 ∧ B < p ∧
      p.Prime ∧ p ∣ D n (2^n*k-1) := by
  obtain ⟨k,_,hk,h3,hmod⟩ := avoid_bounded_primes n B 2 hn
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hu : 0 < u := by omega
  have hm : 2^n-1+1 ≤ 2^n-1+2^n*u := by
    have : 0 < 2^n*u := Nat.mul_pos (Nat.two_pow_pos _) hu
    omega
  have hpow : (2 : ℤ)^(2^n-1+1) ≤ 2^(2^n-1+2^n*u) :=
    pow_le_pow_right₀ (by decide) hm
  rw [pow_succ] at hpow
  have hp : 0 < (2 : ℤ)^(2^n-1) := by positivity
  have hd : D n (2^n*(u+1)-1) ≠ 1 := by
    intro he
    have h := gap_eq_int (n := n) (u := u)
    rw [he, Nat.cast_one] at h
    omega
  obtain ⟨p,hp,hdvd⟩ := Nat.exists_prime_and_dvd hd
  refine ⟨u+1,p,hk,h3,?_ ,hp,hdvd⟩
  by_contra! hb
  have h := (Nat.modEq_zero_iff_dvd.mpr hdvd).symm.trans (hmod p hb hp)
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h.symm)

end A369375

#print axioms A369375.gap_modEq_one_of_dvd
#print axioms A369375.no_finite_prime_cover
#print axioms A369375.exists_large_prime_divisor
