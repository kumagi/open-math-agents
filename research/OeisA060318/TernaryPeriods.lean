import Mathlib

/-! The ternary lifting calculation for the shifted powers of two in A060318. -/

namespace A060318

/-- The coefficient of 3^(k+1) is one modulo three. -/
theorem period_decomposition (k : ℕ) :
    ∃ t : ℕ, (2 : ℕ)^(2*3^k) = 1+3^(k+1)*t ∧ t%3 = 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨t,he,ht⟩ := ih
    refine ⟨t + 3*(3^k)*t^2 + 3*(3^k)^2*t^3, ?_, ?_⟩
    · rw [show 2*3^(k+1) = (2*3^k)*3 by rw [pow_succ]; omega, pow_mul, he]
      simp only [pow_succ (3 : ℕ) (k+1), pow_succ (3 : ℕ) k]
      ring
    · simp [Nat.add_mod, Nat.mul_mod, ht]

theorem period_mod (k : ℕ) : (2 : ℕ)^(2*3^k) % 3^(k+1) = 1 := by
  obtain ⟨t,he,_⟩ := period_decomposition k
  have hpos : 1 < (3 : ℕ)^(k+1) := by
    rw [pow_succ]
    have hp : 0 < (3 : ℕ)^k := by positivity
    omega
  rw [he]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hpos]

/-- The digit of 2^n - 1 at position i, counted from the least significant digit. -/
def digit (i n : ℕ) : ℕ := ((2^n-1)/3^i)%3

private lemma shift_digit {m a c b : ℕ} (hb : 0 < b) (h : m = a + b*c) (ha : 1 ≤ a) :
    ((m-1)/b)%3 = (((a-1)/b)%3 + c)%3 := by
  rw [h, show a+b*c-1 = (a-1)+b*c by omega]
  rw [Nat.add_mul_div_left _ _ hb]
  simp [Nat.add_mod]

/-- The three lifts add an arithmetic progression with unit common difference to the next digit. -/
theorem lift_digit (k r j : ℕ) (hj : j < 3) :
    digit (k+1) (r+j*(2*3^k)) = (digit (k+1) r + j*(2^r % 3))%3 := by
  obtain ⟨t,he,ht⟩ := period_decomposition k
  let b : ℕ := 3^(k+1)
  let a : ℕ := 2^r
  have hb : 0 < b := by dsimp [b]; positivity
  have hb3 : b%3 = 0 := by simp [b, pow_succ]
  have ha : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  have hpow : (2 : ℕ)^(r+j*(2*3^k)) = a*(1+b*t)^j := by
    rw [pow_add, Nat.mul_comm j, pow_mul, he]
  interval_cases j
  · simp [digit]
  · have hEq : (2 : ℕ)^(r+1*(2*3^k)) = a+b*(a*t) := by
      rw [hpow]
      ring
    have h := shift_digit hb hEq ha
    change digit (k+1) (r+1*(2*3^k)) = (digit (k+1) r + a*t)%3 at h
    rw [h]
    simp [a, Nat.add_mod, Nat.mul_mod, ht]
  · have hEq : (2 : ℕ)^(r+2*(2*3^k)) = a+b*(2*a*t+b*a*t^2) := by
      rw [hpow]
      ring
    have h := shift_digit hb hEq ha
    change digit (k+1) (r+2*(2*3^k)) =
      (digit (k+1) r + (2*a*t+b*a*t^2))%3 at h
    rw [h]
    simp [a, Nat.add_mod, Nat.mul_mod, ht, hb3]


/-- Lifting an exponent changes none of its already checked low digits. -/
theorem period_shift (k r j : ℕ) :
    ((2 : ℕ)^(r+j*(2*3^k))-1) % 3^(k+1) =
      ((2 : ℕ)^r-1) % 3^(k+1) := by
  have hm : 1 < (3 : ℕ)^(k+1) := by
    rw [pow_succ]
    have hpow : 0 < (3 : ℕ)^k := by positivity
    omega
  have hp : (2 : ℕ)^(2*3^k) ≡ 1 [MOD 3^(k+1)] := by
    change (2 : ℕ)^(2*3^k)%3^(k+1) = 1%3^(k+1)
    rw [period_mod, Nat.mod_eq_of_lt hm]
  have he : (2 : ℕ)^(r+j*(2*3^k)) ≡ 2^r [MOD 3^(k+1)] := by
    rw [pow_add (2 : ℕ) r (j*(2*3^k)), Nat.mul_comm j (2*3^k), pow_mul (2 : ℕ) (2*3^k) j]
    simpa using (Nat.ModEq.refl (2^r)).mul (hp.pow j)
  exact he.sub (Nat.succ_le_of_lt (by positivity))
    (Nat.succ_le_of_lt (by positivity)) (Nat.ModEq.refl 1)

private lemma pow_two_mod_three (r : ℕ) : (2 : ℕ)^r%3 = 1 ∨ (2 : ℕ)^r%3 = 2 := by
  induction r with
  | zero => exact Or.inl (by decide)
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · rw [h]
      exact Or.inr (by decide)
    · rw [h]
      exact Or.inl (by decide)

/-- Exactly two of the three lifts avoid the digit two at the next position. -/
theorem permitted_lifts (k r : ℕ) :
    ((Finset.range 3).filter (fun j => digit (k+1) (r+j*(2*3^k)) ≠ 2)).card = 2 := by
  have he :
      (Finset.range 3).filter (fun j => digit (k+1) (r+j*(2*3^k)) ≠ 2) =
        (Finset.range 3).filter (fun j => (digit (k+1) r+j*((2 : ℕ)^r%3))%3 ≠ 2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hj : j < 3
    · simp [hj, lift_digit k r j hj]
    · simp [hj]
  rw [he]
  let d := digit (k+1) r
  have hd : d < 3 := Nat.mod_lt _ (by decide)
  change ((Finset.range 3).filter (fun j => (d+j*((2 : ℕ)^r%3))%3 ≠ 2)).card = 2
  have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases pow_two_mod_three r with ha | ha <;> rw [ha] <;>
    rcases hd' with h | h | h <;> rw [h] <;> decide

end A060318

#print axioms A060318.period_decomposition
#print axioms A060318.lift_digit

#print axioms A060318.period_shift
#print axioms A060318.permitted_lifts
