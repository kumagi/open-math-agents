-- Proof by @siddsg7, Left to Solve notes #548695 and #548708 on
-- OeisA113257.conjecture2. The odd-count argument credits @luciusacarr, note #63399.

import FormalConjectures.OEIS.«113257»

/-! Modulo-sixteen restrictions on square terms of A113257. -/

open Finset
open OeisA113257

namespace A113257Mod16

private theorem fourthPower (i : ℕ) :
    ((i : ZMod 16) ^ 2) ^ 2 = if i % 2 = 0 then 0 else 1 := by
  have h : (i : ZMod 16) = ((i % 16 : ℕ) : ZMod 16) := by simp
  rw [h, ← Nat.mod_mod_of_dvd i (show 2 ∣ 16 by decide)]
  have hi := Nat.mod_lt i (by decide : 0 < 16)
  interval_cases (i % 16) <;> decide

-- The modulo-four note on the problem page uses the same count of odd bases.
private theorem countOdds (n : ℕ) :
    (∑ i ∈ range n, if (i + 1) % 2 = 0 then (0 : ZMod 16) else 1) =
      ((n + 1) / 2 : ℕ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, ih]
    split <;> rename_i h
    · have hh : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      simp [hh]
    · have hh : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      simp [hh]

theorem evenIndex (k : ℕ) : (a (2 * k) : ZMod 16) =
    (k : ZMod 16) + (2 * (k : ZMod 16)) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  have hsum : (∑ i ∈ Icc 1 (2 * k), ((i : ZMod 16) ^ 2) ^ ((2 * k - i + 1) ^ 2)) =
      (∑ i ∈ Icc 1 (2 * k), (((if i % 2 = 0 then 0 else 1) : ZMod 16) +
        (if i = 2 * k then (i : ZMod 16) ^ 2 else 0))) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Icc.mp hi
    by_cases hit : i = 2 * k
    · subst i
      simp
    by_cases he : i % 2 = 0
    · have he' : 2 ≤ (2 * k - i + 1) ^ 2 := by
        have hl : 2 ≤ 2 * k - i + 1 := by omega
        have hs := Nat.pow_le_pow_left hl 2
        omega
      obtain ⟨e, hpow⟩ := Nat.exists_eq_add_of_le he'
      rw [hpow, pow_add, fourthPower, if_pos he, zero_mul, if_neg hit, add_zero]
    · have htwo : 2 ∣ 2 * k - i + 1 := by omega
      obtain ⟨e, hpow⟩ := htwo.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
      rw [hpow, pow_mul, fourthPower, if_neg he, one_pow, if_neg hit, add_zero]
  unfold a
  push_cast
  rw [hsum, sum_add_distrib]
  have hcount : (∑ i ∈ Icc 1 (2 * k), if i % 2 = 0 then (0 : ZMod 16) else 1) = (k : ZMod 16) := by
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    have hsize : (2 * k + 1) / 2 = k := by omega
    have h := countOdds (2 * k)
    rw [hsize] at h
    simpa [Nat.add_comm] using h
  have hm : 2 * k ∈ Icc 1 (2 * k) := mem_Icc.mpr ⟨by omega, le_rfl⟩
  simp [hcount, hm]

theorem square_even_index_residues {k : ℕ} (h : IsSquare (a (2 * k))) :
    k % 16 = 0 ∨ k % 16 = 4 ∨ k % 16 = 5 ∨ k % 16 = 13 := by
  rcases h with ⟨r, hr⟩
  have heq : (k : ZMod 16) + (2 * (k : ZMod 16)) ^ 2 = (r : ZMod 16) ^ 2 := by
    rw [← evenIndex, hr, Nat.cast_mul, pow_two]
  have hcheck : ∀ x y : ZMod 16, x + (2*x)^2 = y^2 →
      x.val = 0 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 13 := by decide
  simpa only [ZMod.val_natCast] using hcheck (k : ZMod 16) (r : ZMod 16) heq
private theorem sumOddSquares (n : ℕ) :
    3 * (∑ i ∈ range n, if (i + 1) % 2 = 0 then (0 : ZMod 16) else
      ((i + 1 : ℕ) : ZMod 16) ^ 2) =
    (((n + 1) / 2 : ℕ) : ZMod 16) * (4 * (((n + 1) / 2 : ℕ) : ZMod 16) ^ 2 - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    split <;> rename_i h
    · have hh : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
      simp [hh]
    · have hh : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
      rw [hh]
      have hn : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
      conv_lhs => enter [2, 2, 1]; rw [hn]
      push_cast
      ring

theorem oddIndex (k : ℕ) : 3 * (a (2 * k + 1) : ZMod 16) =
    ((k : ZMod 16) + 1) * (4 * ((k : ZMod 16) + 1) ^ 2 - 1) := by
  have hsum : (∑ i ∈ Icc 1 (2 * k + 1),
      ((i : ZMod 16) ^ 2) ^ ((2 * k + 1 - i + 1) ^ 2)) =
    (∑ i ∈ Icc 1 (2 * k + 1), if i % 2 = 0 then (0 : ZMod 16) else
      (i : ZMod 16) ^ 2) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Icc.mp hi
    by_cases he : i % 2 = 0
    · have he' : 2 ≤ (2 * k + 1 - i + 1) ^ 2 := by
        have hl : 2 ≤ 2 * k + 1 - i + 1 := by omega
        have hs := Nat.pow_le_pow_left hl 2
        omega
      obtain ⟨e, hpow⟩ := Nat.exists_eq_add_of_le he'
      rw [hpow, pow_add, fourthPower, if_pos he, zero_mul, if_pos he]
    · have hbase : (2 * k + 1 - i + 1) % 2 = 1 := by omega
      have hpow : (2 * k + 1 - i + 1) ^ 2 % 2 = 1 := by
        rw [Nat.pow_mod, hbase]
      have hex : ∃ q : ℕ, (2 * k + 1 - i + 1) ^ 2 = 2 * q + 1 :=
        ⟨(2 * k + 1 - i + 1) ^ 2 / 2, by omega⟩
      obtain ⟨q, hq⟩ := hex
      rw [hq, pow_succ, pow_mul, fourthPower, if_neg he, one_pow, one_mul, if_neg he]
  unfold a
  push_cast
  rw [hsum, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  have h := sumOddSquares (2 * k + 1)
  have hsize : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hsize] at h
  simpa [Nat.add_comm] using h

theorem square_odd_index_residues {k : ℕ} (h : IsSquare (a (2 * k + 1))) :
    k % 16 = 0 ∨ k % 16 = 3 ∨ k % 16 = 8 ∨ k % 16 = 15 := by
  rcases h with ⟨r, hr⟩
  have heq := oddIndex k
  rw [hr, Nat.cast_mul, ← pow_two] at heq
  have hcheck : ∀ x y : ZMod 16, 3*y^2 = (x+1)*(4*(x+1)^2-1) →
      x.val = 0 ∨ x.val = 3 ∨ x.val = 8 ∨ x.val = 15 := by decide
  simpa only [ZMod.val_natCast] using hcheck (k : ZMod 16) (r : ZMod 16) heq

theorem square_index_residues {n : ℕ} (h : IsSquare (a n)) :
    n % 32 = 0 ∨ n % 32 = 1 ∨ n % 32 = 7 ∨ n % 32 = 8 ∨
    n % 32 = 10 ∨ n % 32 = 17 ∨ n % 32 = 26 ∨ n % 32 = 31 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hres := square_even_index_residues h
    omega
  · have hres := square_odd_index_residues h
    omega

end A113257Mod16

#print axioms A113257Mod16.square_index_residues
