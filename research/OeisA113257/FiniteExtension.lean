import FormalConjectures.OEIS.«113257»
import Mathlib.FieldTheory.Finite.Basic

/-! Kernel-checked proper divisors for the extension of the A113257 scan. -/

open Finset

namespace A113257Extension

open OeisA113257 (a)

private theorem cast_sum (p n : ℕ) : (a n : ZMod p) =
    ∑ j ∈ range n, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j) ^ 2) := by
  simp only [a, Nat.cast_sum, Nat.cast_pow, ← pow_mul]
  refine sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    simp only [mem_Icc] at hi hj
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨j + 1, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    simp only [mem_Icc] at hi
    rw [show i - 1 + 1 = i by omega, show n - (i - 1) = n - i + 1 by omega]


private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private def residue (p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (residue p n j + modPower p 5 (j + 1) (2 * (n - j)^2)) % p

private theorem residue_cast (p n : ℕ) (hn : n ≤ 700) (k : ℕ) :
    (residue p n k : ZMod p) = ∑ j ∈ range k, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j)^2) := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    have hexp : 2 * (n - k)^2 < 16^5 := calc
      2 * (n - k)^2 ≤ 2 * 700^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 16^5 := by decide
    rw [residue, ZMod.natCast_mod, Nat.cast_add, modPower_eq _ _ _ _ hexp,
      ZMod.natCast_mod, Nat.cast_pow, ih, sum_range_succ]

private theorem large_value (n : ℕ) (hn : 5 ≤ n) : 11813441 < a n := by
  have hterm : (2 ^ 2) ^ ((n - 2 + 1) ^ 2) ≤ a n := by
    unfold a
    exact single_le_sum (f := fun i => (i ^ 2) ^ ((n - i + 1)^2)) (fun i _ => Nat.zero_le _)
      (mem_Icc.mpr (by omega) : 2 ∈ Icc 1 n)
  have hpow : 16 ≤ (n - 2 + 1)^2 := Nat.pow_le_pow_left (by omega : 4 ≤ n - 2 + 1) 2
  exact (show 11813441 < (2 ^ 2 : ℕ)^16 by decide).trans_le
    ((Nat.pow_le_pow_right (by decide) hpow).trans hterm)


private theorem not_prime_of_proper_divisor_row {d n : ℕ} (hlo : 3 ≤ n) (hn : n ≤ 700)
    (hd1 : 1 < d) (hdlt : d ≤ 11813441) (hres : residue d n n = 0)
    (hsmall : 5 ≤ n ∨ d = 2) : ¬ (a n).Prime := by
  have hdvd : d ∣ a n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_sum, ← residue_cast d n hn, hres, Nat.cast_zero]
  have hlt : d < a n := by
    rcases hsmall with hl | rfl
    · exact hdlt.trans_lt (large_value n hl)
    · by_cases hh : 5 ≤ n
      · exact hdlt.trans_lt (large_value n hh)
      · interval_cases n <;> simp [OeisA113257.a_3, OeisA113257.a_4]
  intro hp
  exact (Nat.ne_of_lt hlt) ((hp.dvd_iff_eq (by omega)).mp hdvd).symm


def gaps : List ℕ := [510, 606, 609, 637, 653, 678, 694]

private def rowOK : ℕ × ℕ → Bool
  | (d, n) => if d = 0 then decide (n ∈ gaps) else
      decide (1 < d ∧ d ≤ 11813441 ∧ n ≤ 700 ∧ residue d n n = 0 ∧ (5 ≤ n ∨ d = 2))

private def rows0 : List (ℕ × ℕ) := ([17, 5, 2, 2, 37, 13, 2, 2, 6179783, 0, 2, 2, 3, 263, 2, 2, 3, 13, 2, 2] : List ℕ).zipIdx 501

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows0_ok : rows0.all rowOK = true := by decide +kernel

private def rows1 : List (ℕ × ℕ) := ([3, 3, 2, 2, 5, 3, 2, 2, 271, 3, 2, 2, 157, 7, 2, 2, 7, 5, 2, 2] : List ℕ).zipIdx 521

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows1_ok : rows1.all rowOK = true := by decide +kernel

private def rows2 : List (ℕ × ℕ) := ([31, 13, 2, 2, 76831, 83, 2, 2, 3, 5, 2, 2, 3, 1841383, 2, 2, 3, 3, 2, 2] : List ℕ).zipIdx 541

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows2_ok : rows2.all rowOK = true := by decide +kernel

private def rows3 : List (ℕ × ℕ) := ([5, 3, 2, 2, 7, 3, 2, 2, 11, 3467, 2, 2, 7, 5, 2, 2, 5, 11, 2, 2] : List ℕ).zipIdx 561

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows3_ok : rows3.all rowOK = true := by decide +kernel

private def rows4 : List (ℕ × ℕ) := ([47, 7, 2, 2, 3, 5, 2, 2, 3, 1051, 2, 2, 3, 3, 2, 2, 139, 3, 2, 2] : List ℕ).zipIdx 581

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows4_ok : rows4.all rowOK = true := by decide +kernel

private def rows5 : List (ℕ × ℕ) := ([7, 3, 2, 2, 7, 0, 2, 2, 0, 7, 2, 2, 5, 73, 2, 2, 101, 23, 2, 2] : List ℕ).zipIdx 601

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows5_ok : rows5.all rowOK = true := by decide +kernel

private def rows6 : List (ℕ × ℕ) := ([3, 37, 2, 2, 3, 79, 2, 2, 3, 3, 2, 2, 17, 3, 2, 2, 0, 3, 2, 2] : List ℕ).zipIdx 621

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows6_ok : rows6.all rowOK = true := by decide +kernel

private def rows7 : List (ℕ × ℕ) := ([61631, 227, 2, 2, 1109, 11, 2, 2, 5, 5, 2, 2, 0, 139, 2, 2, 3, 43, 2, 2] : List ℕ).zipIdx 641

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows7_ok : rows7.all rowOK = true := by decide +kernel

private def rows8 : List (ℕ × ℕ) := ([3, 23, 2, 2, 3, 3, 2, 2, 47, 3, 2, 2, 29, 3, 2, 2, 5, 0, 2, 2] : List ℕ).zipIdx 661

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows8_ok : rows8.all rowOK = true := by decide +kernel

private def rows9 : List (ℕ × ℕ) := ([7, 137, 2, 2, 39847, 5, 2, 2, 14087, 7, 2, 2, 3, 0, 2, 2, 3, 7, 2, 2] : List ℕ).zipIdx 681

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows9_ok : rows9.all rowOK = true := by decide +kernel

private def table := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9

private theorem tableOK : table.all rowOK = true := by
  simp only [table, List.all_append, rows0_ok, rows1_ok, rows2_ok, rows3_ok, rows4_ok, rows5_ok, rows6_ok, rows7_ok, rows8_ok, rows9_ok, Bool.true_and]

set_option maxRecDepth 16384 in
private theorem tableIndices : table.map Prod.snd = List.range' 501 200 := by decide +kernel

/-- The scan's proper divisors prove compositeness outside its explicit gaps. -/
theorem not_prime_extension (n : ℕ) (hn : 501 ≤ n) (hn' : n ≤ 700) (he : n ∉ gaps) :
    ¬(a n).Prime := by
  have hmem : n ∈ table.map Prod.snd := by
    rw [tableIndices, List.mem_range']
    exact ⟨n-501, by omega, by omega⟩
  obtain ⟨⟨d,k⟩, hrow, hk⟩ := List.mem_map.mp hmem
  change k = n at hk
  subst k
  have hcheck := (List.all_eq_true (p := rowOK)).mp tableOK _ hrow
  simp only [rowOK] at hcheck
  split_ifs at hcheck with hd
  · exact False.elim (he (of_decide_eq_true hcheck))
  obtain ⟨hd1, hdlt, _, hres, hsmall⟩ := of_decide_eq_true hcheck
  exact not_prime_of_proper_divisor_row (by omega) hn' hd1 hdlt hres hsmall

private theorem not_prime_of_extra_factor {d n : ℕ} (hstart : 501 ≤ n) (hstop : n ≤ 700)
    (hd : 1 < d) (hsize : d < 4^32) (hres : residue d n n = 0) : ¬(a n).Prime := by
  have hdiv : d ∣ a n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_sum, ← residue_cast d n hstop, hres, Nat.cast_zero]
  have hterm : (2 ^ 2) ^ ((n - 2 + 1) ^ 2) ≤ a n := by
    unfold a
    exact single_le_sum (f := fun i => (i ^ 2) ^ ((n - i + 1)^2))
      (fun i _ => Nat.zero_le _) (mem_Icc.mpr (by omega) : 2 ∈ Icc 1 n)
  rw [show n-2+1 = n-1 by omega] at hterm
  have hterm' : 4^((n-1)^2) ≤ a n := by
    convert hterm using 1 <;> norm_num
  have hp : 32 ≤ (n-1)^2 :=
    (by decide : 32 ≤ 500^2).trans (Nat.pow_le_pow_left (by omega) _)
  have hlt := hsize.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 4) hp).trans hterm')
  intro h
  exact (Nat.ne_of_lt hlt) ((h.dvd_iff_eq (by omega)).mp hdiv).symm

theorem not_prime_653 : ¬(a 653).Prime :=
  not_prime_of_extra_factor (d := 85036321) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem not_prime_694 : ¬(a 694).Prime :=
  not_prime_of_extra_factor (d := 111509771) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem not_prime_extension_except_five (n : ℕ) (hn : 501 ≤ n) (hn' : n ≤ 700)
    (he : n ≠ 510 ∧ n ≠ 606 ∧ n ≠ 609 ∧ n ≠ 637 ∧ n ≠ 678) : ¬(a n).Prime := by
  by_cases h653 : n = 653
  · subst n
    exact not_prime_653
  by_cases h694 : n = 694
  · subst n
    exact not_prime_694
  apply not_prime_extension n hn hn'
  simp only [gaps, List.mem_cons, List.not_mem_nil, or_false]
  omega

end A113257Extension

#print axioms A113257Extension.not_prime_extension

#print axioms A113257Extension.not_prime_extension_except_five
