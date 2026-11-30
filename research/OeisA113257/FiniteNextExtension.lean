import FormalConjectures.OEIS.«113257»
import Mathlib.FieldTheory.Finite.Basic

/-! Kernel-checked proper divisors for the extension of the A113257 scan. -/

open Finset

namespace A113257NextExtension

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
  | j + 1 => (residue p n j + modPower p 6 (j + 1) (2 * (n - j)^2)) % p

private theorem residue_cast (p n : ℕ) (hn : n ≤ 1000) (k : ℕ) :
    (residue p n k : ZMod p) = ∑ j ∈ range k, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j)^2) := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    have hexp : 2 * (n - k)^2 < 16^6 := calc
      2 * (n - k)^2 ≤ 2 * 1000^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 16^6 := by decide
    rw [residue, ZMod.natCast_mod, Nat.cast_add, modPower_eq _ _ _ _ hexp,
      ZMod.natCast_mod, Nat.cast_pow, ih, sum_range_succ]

private theorem large_value (n : ℕ) (hn : 5 ≤ n) : 300000000 < a n := by
  have hterm : (2 ^ 2) ^ ((n - 2 + 1) ^ 2) ≤ a n := by
    unfold a
    exact single_le_sum (f := fun i => (i ^ 2) ^ ((n - i + 1)^2)) (fun i _ => Nat.zero_le _)
      (mem_Icc.mpr (by omega) : 2 ∈ Icc 1 n)
  have hpow : 16 ≤ (n - 2 + 1)^2 := Nat.pow_le_pow_left (by omega : 4 ≤ n - 2 + 1) 2
  exact (show 300000000 < (2 ^ 2 : ℕ)^16 by decide).trans_le
    ((Nat.pow_le_pow_right (by decide) hpow).trans hterm)


private theorem not_prime_of_proper_divisor_row {d n : ℕ} (hlo : 3 ≤ n) (hn : n ≤ 1000)
    (hd1 : 1 < d) (hdlt : d ≤ 300000000) (hres : residue d n n = 0)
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



def gaps : List ℕ := [793, 857, 893, 901, 905, 965, 969]

private def rowOK : ℕ × ℕ → Bool
  | (d, n) => if d = 0 then decide (n ∈ gaps) else
      decide (1 < d ∧ d ≤ 300000000 ∧ n ≤ 1000 ∧ residue d n n = 0 ∧ (5 ≤ n ∨ d = 2))


private def rows0 : List (ℕ × ℕ) := ([3, 3, 2, 2, 617, 3, 2, 2, 7, 3, 2, 2, 5, 23, 2, 2, 53, 7, 2, 2] : List ℕ).zipIdx 701

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows0_ok : rows0.all rowOK = true := by decide +kernel

private def rows1 : List (ℕ × ℕ) := ([83719, 11, 2, 2, 5, 173, 2, 2, 3, 149, 2, 2, 3, 7, 2, 2, 3, 3, 2, 2] : List ℕ).zipIdx 721

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows1_ok : rows1.all rowOK = true := by decide +kernel

private def rows2 : List (ℕ × ℕ) := ([727, 3, 2, 2, 23, 3, 2, 2, 5, 5, 2, 2, 11, 149, 2, 2, 7, 43, 2, 2] : List ℕ).zipIdx 741

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows2_ok : rows2.all rowOK = true := by decide +kernel

private def rows3 : List (ℕ × ℕ) := ([5, 61, 2, 2, 3, 7, 2, 2, 3, 53077, 2, 2, 3, 3, 2, 2, 5, 3, 2, 2] : List ℕ).zipIdx 761

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows3_ok : rows3.all rowOK = true := by decide +kernel

private def rows4 : List (ℕ × ℕ) := ([41, 3, 2, 2, 53, 5, 2, 2, 37, 1259, 2, 2, 0, 139, 2, 2, 19, 67, 2, 2] : List ℕ).zipIdx 781

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows4_ok : rows4.all rowOK = true := by decide +kernel

private def rows5 : List (ℕ × ℕ) := ([3, 5, 2, 2, 3, 1237, 2, 2, 3, 3, 2, 2, 5, 3, 2, 2, 43, 3, 2, 2] : List ℕ).zipIdx 801

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows5_ok : rows5.all rowOK = true := by decide +kernel

private def rows6 : List (ℕ × ℕ) := ([6229, 24709, 2, 2, 5, 13, 2, 2, 473597, 269069, 2, 2, 78614117, 131, 2, 2, 3, 5, 2, 2] : List ℕ).zipIdx 821

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows6_ok : rows6.all rowOK = true := by decide +kernel

private def rows7 : List (ℕ × ℕ) := ([3, 7, 2, 2, 3, 3, 2, 2, 5, 3, 2, 2, 1097, 3, 2, 2, 0, 89, 2, 2] : List ℕ).zipIdx 841

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows7_ok : rows7.all rowOK = true := by decide +kernel

private def rows8 : List (ℕ × ℕ) := ([5, 467, 2, 2, 7, 13, 2, 2, 2267933, 121993, 2, 2, 3, 5, 2, 2, 3, 17, 2, 2] : List ℕ).zipIdx 861

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows8_ok : rows8.all rowOK = true := by decide +kernel

private def rows9 : List (ℕ × ℕ) := ([3, 3, 2, 2, 7, 3, 2, 2, 5259209, 3, 2, 2, 0, 10009, 2, 2, 829, 13, 2, 2] : List ℕ).zipIdx 881

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows9_ok : rows9.all rowOK = true := by decide +kernel

private def rows10 : List (ℕ × ℕ) := ([0, 5, 2, 2, 0, 241469, 2, 2, 3, 7, 2, 2, 3, 439, 2, 2, 3, 3, 2, 2] : List ℕ).zipIdx 901

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows10_ok : rows10.all rowOK = true := by decide +kernel

private def rows11 : List (ℕ × ℕ) := ([13, 3, 2, 2, 5, 3, 2, 2, 13, 127, 2, 2, 1873, 13, 2, 2, 29, 5, 2, 2] : List ℕ).zipIdx 921

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows11_ok : rows11.all rowOK = true := by decide +kernel

private def rows12 : List (ℕ × ℕ) := ([113, 2939, 2, 2, 3, 877, 2, 2, 3, 5, 2, 2, 3, 3, 2, 2, 698821, 3, 2, 2] : List ℕ).zipIdx 941

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows12_ok : rows12.all rowOK = true := by decide +kernel

private def rows13 : List (ℕ × ℕ) := ([5, 3, 2, 2, 0, 131, 2, 2, 0, 48649, 2, 2, 41, 5, 2, 2, 5, 7, 2, 2] : List ℕ).zipIdx 961

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows13_ok : rows13.all rowOK = true := by decide +kernel

private def rows14 : List (ℕ × ℕ) := ([3, 73, 2, 2, 3, 5, 2, 2, 3, 3, 2, 2, 83, 3, 2, 2, 19, 3, 2, 2] : List ℕ).zipIdx 981

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem rows14_ok : rows14.all rowOK = true := by decide +kernel

private def table := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14

private theorem tableOK : table.all rowOK = true := by
  simp only [table, List.all_append, rows0_ok, rows1_ok, rows2_ok, rows3_ok, rows4_ok, rows5_ok, rows6_ok, rows7_ok, rows8_ok, rows9_ok, rows10_ok, rows11_ok, rows12_ok, rows13_ok, rows14_ok, Bool.true_and]

set_option maxRecDepth 16384 in
private theorem tableIndices : table.map Prod.snd = List.range' 701 300 := by decide +kernel

/-- The scan's proper divisors prove compositeness outside its explicit gaps. -/
theorem not_prime_extension (n : ℕ) (hn : 701 ≤ n) (hn' : n ≤ 1000) (he : n ∉ gaps) :
    ¬(a n).Prime := by
  have hmem : n ∈ table.map Prod.snd := by
    rw [tableIndices, List.mem_range']
    exact ⟨n-701, by omega, by omega⟩
  obtain ⟨⟨d,k⟩, hrow, hk⟩ := List.mem_map.mp hmem
  change k = n at hk
  subst k
  have hcheck := (List.all_eq_true (p := rowOK)).mp tableOK _ hrow
  simp only [rowOK] at hcheck
  split_ifs at hcheck with hd
  · exact False.elim (he (of_decide_eq_true hcheck))
  obtain ⟨hd1, hdlt, _, hres, hsmall⟩ := of_decide_eq_true hcheck
  exact not_prime_of_proper_divisor_row (by omega) hn' hd1 hdlt hres hsmall


end A113257NextExtension

#print axioms A113257NextExtension.not_prime_extension
