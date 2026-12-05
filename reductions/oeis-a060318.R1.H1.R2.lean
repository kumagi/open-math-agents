import OMAReductions.R_oeis_a060318_R1

/-!
# A060318: a two-digit test at a variable ternary position

Credit: @kumagi. Source: https://oeis.org/A060318

Write an odd exponent as n = 1 + 2·3^v·u with 3 not dividing u.
If the ternary expansion of 2^n-1 omits 2, then u must be 2 or 8 modulo 9.
The two digits tested move with v; no bound on v or n is needed.
-/

namespace OMA.R_oeis_a060318_R1_H1_R2

private theorem digit_ne_two (i x : ℕ) (h : 2 ∉ Nat.digits 3 x) :
    x / 3^i % 3 ≠ 2 := by
  induction i generalizing x with
  | zero =>
    by_cases hx : x = 0
    · simp [hx]
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)] at h
      simp only [List.mem_cons, not_or] at h
      simpa [eq_comm] using h.1
  | succ i ih =>
    by_cases hx : x = 0
    · simp [hx]
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)] at h
      simp only [List.mem_cons, not_or] at h
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using ih (x/3) h.2

private theorem clean_window {x : ℕ} (h : 2 ∉ Nat.digits 3 x) (i : ℕ) :
    let r := x / 3^i % 9
    r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by
  have h₀ := digit_ne_two i x h
  have h₁ := digit_ne_two (i+1) x h
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h₁
  dsimp
  omega

-- Cubing preserves the normalized leading coefficient modulo nine.
private theorem lift_four (v : ℕ) : ∃ w : ℕ,
    4^(3^(v+1)) = 1 + (9*3^v)*(7+9*w) := by
  induction v with
  | zero => exact ⟨0, by decide⟩
  | succ v ih =>
    obtain ⟨w, hw⟩ := ih
    let c := 7+9*w
    refine ⟨w + 3^v*c^2 + 3*(3^v)^2*c^3, ?_⟩
    rw [pow_succ 3 (v+1), pow_mul, hw, pow_succ 3 v]
    dsimp [c]
    ring

private theorem lift_unit (v w u : ℕ) : ∃ t : ℕ,
    (1 + 9*3^v*(7+9*w))^u = 1 + 9*3^v*(7*u+9*t) := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t+w+3^v*(7*u+9*t)*(7+9*w), ?_⟩
    rw [pow_succ, ht]
    ring

private theorem unit_classes {v u : ℕ} (hu : ¬3 ∣ u)
    (clean : 2 ∉ Nat.digits 3 (2^(2*(3^v*u)+1)-1)) :
    u % 9 = 2 ∨ u % 9 = 8 := by
  have shape (k : ℕ) : 2^(2*k+1) = 2 * 4^k := by rw [pow_succ, pow_mul]; ring
  cases v with
  | zero =>
    simp only [pow_zero, one_mul] at clean
    have h := clean_window clean 1
    simp only [shape, pow_one] at h
    have per : 4^u ≡ 4^(u%9) [MOD 27] := by
      conv_lhs => rw [← Nat.mod_add_div u 9, pow_add, pow_mul]
      simpa using (Nat.ModEq.refl (4^(u%9))).mul
        ((show 4^9 ≡ 1 [MOD 27] by decide).pow (u/9))
    change 4^u % 27 = 4^(u%9) % 27 at per
    have pos : 0 < 4^u := by positivity
    have hr := Nat.mod_lt u (by decide : 0 < 9)
    generalize hrem : u % 9 = r at *
    interval_cases r <;> norm_num at per ⊢ <;> omega
  | succ v =>
    obtain ⟨w, hw⟩ := lift_four v
    obtain ⟨t, ht⟩ := lift_unit v w u
    have hex : 2^(2*(3^(v+1)*u)+1)-1 = 1 + 3^(v+2)*(2*(7*u+9*t)) := by
      rw [shape, pow_mul, hw, ht, pow_add]
      have : 2*(1+9*3^v*(7*u+9*t)) = 2+3^v*3^2*(2*(7*u+9*t)) := by ring
      omega
    have h := clean_window clean (v+2)
    rw [hex] at h
    have hpow : 1 < 3^(v+2) := by
      exact one_lt_pow₀ (by decide) (by omega)
    simp only [Nat.add_mul_div_left _ _ (by omega : 0 < 3^(v+2)),
      Nat.div_eq_of_lt hpow, zero_add] at h
    omega

def H1 : Prop :=
  ∀ v u : ℕ, u % 9 = 2 → 2 * (3^v*u) + 1 ≠ 5 →
    2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

def H2 : Prop :=
  ∀ v u : ℕ, u % 9 = 8 → 2 ∈ Nat.digits 3 (2^(2*(3^v*u)+1)-1)

theorem main : H1 → H2 → OMA.R_oeis_a060318_R1.H1 := by
  intro h₁ h₂ n hn hlo hne
  obtain ⟨k, hk⟩ := hn
  have hf : FiniteMultiplicity 3 k := Nat.finiteMultiplicity_iff.mpr ⟨by decide, by omega⟩
  obtain ⟨u, hu, hunit⟩ := hf.exists_eq_pow_mul_and_not_dvd
  rw [hk, hu] at hne ⊢
  by_contra h
  rcases unit_classes hunit h with h₂mod | h₈mod
  · exact h (h₁ _ _ h₂mod hne)
  · exact h (h₂ _ _ h₈mod)

end OMA.R_oeis_a060318_R1_H1_R2
