import Mathlib

/-!
# Primality certificates with one base per prime factor

The special case used by the A233549 scan needs a complete factorization
of the square root of the candidate minus one.
-/

namespace TotientQuadraticPrimes

/-- A full Lucas certificate can use different bases for different
prime factors of the exponent. -/
theorem lucas_multiple_bases (p : ℕ) (hp : 1 < p)
    (h : ∀ q : ℕ, q.Prime → q ∣ p - 1 →
      ∃ a : ZMod p, a^(p - 1) = 1 ∧ a^((p - 1) / q) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨(zero_lt_one.trans hp).ne'⟩
  rw [Nat.prime_iff_card_units]
  apply (Nat.card_units_zmod_lt_sub_one hp).antisymm
  apply Nat.le_of_dvd Fintype.card_pos
  by_contra hd
  let c := (p - 1).gcd (Fintype.card (ZMod p)ˣ)
  obtain ⟨k, hk⟩ : c ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hk1 : k ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hk
    exact hd (hk ▸ Nat.gcd_dvd_right (p - 1) (Fintype.card (ZMod p)ˣ))
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqd : c * q ∣ p - 1 := by
    rw [hk]
    exact mul_dvd_mul_left c hqk
  have hq' : q ∣ p - 1 := (dvd_mul_left _ _).trans hqd
  obtain ⟨a, ha, hb⟩ := h q hq hq'
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne a (a^(p - 2)) (by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact ha)
  have hu : orderOf a ∣ Fintype.card (ZMod p)ˣ := by
    change orderOf ((Units.coeHom _) u) ∣ _
    rw [orderOf_injective (Units.coeHom _) Units.val_injective]
    exact orderOf_dvd_card
  have hc : orderOf a ∣ c := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) hu
  apply hb (orderOf_dvd_iff_pow_eq_one.mp _)
  exact hc.trans ((Nat.dvd_div_iff_mul_dvd hq').mpr (by simpa [mul_comm] using hqd))

/-- Modular exponentiation by repeated squaring in the binary exponent. -/
def powMod (m a k : ℕ) : ℕ :=
  Nat.binaryRec (1 % m)
    (fun b _ v => (v * v * (if b then a else 1)) % m) k

theorem powMod_bit (m a k : ℕ) (b : Bool) :
    powMod m a (k.bit b) =
      (powMod m a k * powMod m a k * (if b then a else 1)) % m := by
  rw [powMod, Nat.binaryRec_eq]
  · rfl
  · left
    simp only [Bool.false_eq_true, if_false, mul_one, ← Nat.mul_mod]

theorem cast_powMod (m a k : ℕ) : (powMod m a k : ZMod m) = (a : ZMod m)^k := by
  induction k using Nat.binaryRec with
  | zero => simp [powMod, ZMod.natCast_mod]
  | bit b k ih =>
    rw [powMod_bit, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih]
    cases b <;> simp [Nat.two_mul, pow_add]

theorem powMod_lt {m : ℕ} (hm : 0 < m) (a k : ℕ) : powMod m a k < m := by
  induction k using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b k _ => rw [powMod_bit]; exact Nat.mod_lt _ hm

private theorem mem_of_prime_dvd_list_prod {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ t ∈ fs, t.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp hd with hqt | hqts
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hf _ (by simp))).mp hqt))
    · exact List.mem_cons.mpr (.inr (ih (fun u hu => hf u (List.mem_cons_of_mem t hu)) hqts))

/-- Given the factorization of a positive root, the square plus one
is prime if every prime factor has a suitable modular witness. -/
theorem square_add_one_prime (a : ℕ) (ha : 0 < a) (fs : List ℕ) (hf : fs.prod = a)
    (hfp : ∀ q ∈ fs, q.Prime)
    (hcheck : ∀ q ∈ fs, ∃ b : ℕ, powMod (a^2+1) b (a^2) = 1 ∧
      powMod (a^2+1) b (a^2 / q) ≠ 1) : (a^2+1).Prime := by
  let p := a^2+1
  have hp : 1 < p := Nat.lt_of_sub_pos (by
    dsimp [p]
    positivity)
  apply lucas_multiple_bases p hp
  intro q hq hqd
  have he : p-1 = a^2 := Nat.add_sub_cancel _ _
  rw [he] at hqd ⊢
  have hqf : q ∈ fs := mem_of_prime_dvd_list_prod hq fs hfp
    (hf ▸ hq.dvd_of_dvd_pow hqd)
  obtain ⟨b, hb, hb'⟩ := hcheck q hqf
  refine ⟨(b : ZMod p), ?_, ?_⟩
  · rw [← cast_powMod, hb, Nat.cast_one]
  · rw [← cast_powMod]
    intro heq
    apply hb'
    have hh := congrArg ZMod.val heq
    have hlt := powMod_lt (zero_lt_one.trans hp) b (a^2 / q)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt hp] using hh

/-- The million-range record prime is checked by executable Lean arithmetic. -/
theorem record_968848_prime : Nat.Prime 81229924874649601 := by
  change Nat.Prime (285008640^2+1)
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 23, 461]
  apply square_add_one_prime _ (by decide) fs (by decide +kernel)
  · have hp : fs.all (fun q => decide q.Prime) = true := by decide +kernel
    intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp hp q hq)
  · intro q hq
    simp [fs] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩
    · exact ⟨3, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩

/-- A certified witness of the catalog formula at the million-range record index. -/
theorem record_968848_witness :
    ∃ p < 968848, p.Prime ∧ Nat.Prime (((p + 1) * (968848-p).totient)^2 + 1) := by
  refine ⟨643, by decide, by norm_num, ?_⟩
  have ht : (968205 : ℕ).totient = 442560 := by
    change (3 * (5 * (7 * 9221)) : ℕ).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 3 (5 * (7 * 9221))),
      Nat.totient_mul (by decide : Nat.Coprime 5 (7 * 9221)),
      Nat.totient_mul (by decide : Nat.Coprime 7 9221),
      Nat.totient_prime (by decide : (3 : ℕ).Prime),
      Nat.totient_prime (by decide : (5 : ℕ).Prime),
      Nat.totient_prime (by decide : (7 : ℕ).Prime),
      Nat.totient_prime (by norm_num : (9221 : ℕ).Prime)]
  rw [show 968848 - 643 = (968205 : ℕ) by decide, ht]
  exact record_968848_prime

set_option maxRecDepth 20000 in
/-- Primality of the ten-million-range record, whose value exceeds 64 bits. -/
theorem record_8506895_prime : Nat.Prime 26656029572489017601 := by
  change Nat.Prime (5162947760^2+1)
  let fs : List ℕ := [2, 2, 2, 2, 5, 607, 106321]
  apply square_add_one_prime _ (by decide) fs (by decide +kernel)
  · intro q hq
    simp [fs] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp [fs] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨3, by decide +kernel, by decide +kernel⟩
    · exact ⟨3, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩
    · exact ⟨2, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 20000 in
/-- The large certified prime is an actual witness to the formula. -/
theorem record_8506895_witness :
    ∃ p < 8506895, p.Prime ∧ Nat.Prime (((p + 1) * (8506895-p).totient)^2 + 1) := by
  refine ⟨1213, by decide, by norm_num, ?_⟩
  have ht : (8505682 : ℕ).totient = 4252840 := by
    change (2 * 4252841 : ℕ).totient = _
    rw [Nat.totient_mul (by decide : Nat.Coprime 2 4252841),
      Nat.totient_prime Nat.prime_two, Nat.totient_prime (by norm_num : (4252841 : ℕ).Prime)]
  rw [show 8506895 - 1213 = (8505682 : ℕ) by decide, ht]
  exact record_8506895_prime

end TotientQuadraticPrimes

#print axioms TotientQuadraticPrimes.lucas_multiple_bases
#print axioms TotientQuadraticPrimes.square_add_one_prime
#print axioms TotientQuadraticPrimes.record_968848_prime
#print axioms TotientQuadraticPrimes.record_968848_witness
#print axioms TotientQuadraticPrimes.record_8506895_prime
#print axioms TotientQuadraticPrimes.record_8506895_witness
