import Mathlib.NumberTheory.LucasPrimality

/-! Compact kernel certificates for exact primality and full factorization. -/

namespace A166944Certificates

/-- Every prime divisor of a product of primes belongs to the given list. -/
theorem mem_of_prime_dvd_prod {q : ℕ} {factors : List ℕ}
    (hq : q.Prime) (hf : factors.Forall Nat.Prime) (hd : q ∣ factors.prod) :
    q ∈ factors := by
  induction factors with
  | nil =>
    exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := (List.forall_cons _ _ _).mp hf
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hpq | htail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpq))
    · exact List.mem_cons.mpr (Or.inr (ih hps htail))

theorem primes_nil : ([] : List ℕ).Forall Nat.Prime := by simp

theorem primes_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hs : ps.Forall Nat.Prime) :
    (p :: ps).Forall Nat.Prime := (List.forall_cons _ _ _).mpr ⟨hp, hs⟩

/-- Modular powering with four exponent bits consumed at each recursive call. -/
def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | fuel + 1, a, e => (modPower m fuel a (e / 16)) ^ 16 * a ^ (e % 16) % m

theorem modPower_eq (m : ℕ) : ∀ fuel a e : ℕ, e < 16 ^ fuel →
    modPower m fuel a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | fuel + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ fuel := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m fuel a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

/-- Arithmetic tests for a Lucas certificate on a number word below 2^64. -/
def lucasCheck (p a : ℕ) (factors : List ℕ) : Bool :=
  decide (1 < p ∧ p < 18446744073709551616 ∧ factors.prod = p-1 ∧
    modPower p 16 a (p-1) = 1) &&
  factors.all (fun q => decide (modPower p 16 a ((p-1)/q) ≠ 1))

theorem prime_of_lucasCheck {p a : ℕ} {factors : List ℕ}
    (hf : factors.Forall Nat.Prime) (h : lucasCheck p a factors = true) :
    p.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hp, hsize, hprod, hfull⟩, hdiv⟩ := h
  have hone : 1 % p = 1 := Nat.mod_eq_of_lt hp
  have he : ∀ e ≤ p-1, (a : ZMod p)^e = 1 ↔ modPower p 16 a e = 1 := by
    intro e hle
    have hlim : e < 16^16 := by omega
    rw [modPower_eq p 16 a e hlim, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
      ZMod.natCast_eq_natCast_iff', hone]
  apply lucas_primality p (a : ZMod p) ((he _ le_rfl).mpr hfull)
  intro q hq hd
  have hm : q ∈ factors := mem_of_prime_dvd_prod hq hf (hprod ▸ hd)
  have hne := hdiv q hm
  exact fun heq => hne ((he _ (Nat.div_le_self _ _)).mp heq)

end A166944Certificates

#print axioms A166944Certificates.prime_of_lucasCheck
