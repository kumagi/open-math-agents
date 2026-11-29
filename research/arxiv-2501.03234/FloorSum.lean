import Mathlib

namespace OMA.HardyFloorSum

open Finset

/-- Sum of the integer parts of (a i + b) / m for 0 ≤ i < n. -/
def floorSum (n m a b : ℕ) : ℕ :=
  ∑ i ∈ range n, (a * i + b) / m

theorem floorSum_split (n m a b : ℕ) (hm : 0 < m) :
    floorSum n m a b =
      (a / m) * (n * (n - 1) / 2) + n * (b / m) +
        floorSum n m (a % m) (b % m) := by
  have step (i : ℕ) : (a * i + b) / m =
      a / m * i + b / m + (a % m * i + b % m) / m := by
    have numerator : a * i + b =
        (a % m * i + b % m) + (a / m * i + b / m) * m := by
      calc
        _ = (m * (a / m) + a % m) * i + (m * (b / m) + b % m) := by
          rw [Nat.div_add_mod, Nat.div_add_mod]
        _ = _ := by ring
    rw [numerator, Nat.add_mul_div_right _ _ hm]
    omega
  simp_rw [floorSum, step, sum_add_distrib]
  rw [← mul_sum, sum_range_id]
  simp [Nat.mul_comm]

private theorem floor_eq_count (m c u : ℕ) (hm : 0 < m) (hu : c / m ≤ u) :
    c / m = ∑ j ∈ Icc 1 u, if m * j ≤ c then 1 else 0 := by
  rw [sum_boole]
  have heq : (Icc 1 u).filter (fun j => m * j ≤ c) = Icc 1 (c / m) := by
    ext j
    simp only [mem_filter, mem_Icc]
    rw [mul_comm m j, ← Nat.le_div_iff_mul_le hm]
    omega
  rw [heq, Nat.card_Icc]
  simp

private theorem ceiling_le_iff {m a b j i : ℕ} (ha : 0 < a) (hbm : b < m)
    (hj : 1 ≤ j) :
    (m * j - b + (a - 1)) / a ≤ i ↔ m * j ≤ a * i + b := by
  have hb : b < m * j := hbm.trans_le (by simpa using Nat.mul_le_mul_left m hj)
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_eq_add_one, Nat.add_mul,
    one_mul, mul_comm i a]
  omega

/-- Count lattice points by their other coordinate after reducing a and b modulo m. -/
theorem floorSum_transpose (n m a b : ℕ) (hn : 0 < n) (ha : 0 < a)
    (hb : b < m) :
    let u := (a * (n - 1) + b) / m
    floorSum n m a b = n * u - floorSum u a m (m - b + (a - 1)) := by
  let u := (a * (n - 1) + b) / m
  change floorSum n m a b = n * u - floorSum u a m (m - b + (a - 1))
  let lower (j : ℕ) := (m * j - b + (a - 1)) / a
  have hm : 0 < m := by omega
  have lower_le (j : ℕ) (hj : j ∈ Icc 1 u) : lower j ≤ n - 1 := by
    obtain ⟨hjl, hju⟩ := mem_Icc.mp hj
    apply (ceiling_le_iff ha hb hjl).mpr
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp hju
  have row (i : ℕ) (hi : i ∈ range n) :
      (a * i + b) / m = ∑ j ∈ Icc 1 u, if m * j ≤ a * i + b then 1 else 0 := by
    apply floor_eq_count _ _ _ hm
    exact Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left a (by have := mem_range.mp hi; omega)) b)
  have column (j : ℕ) (hj : j ∈ Icc 1 u) :
      (∑ i ∈ range n, if m * j ≤ a * i + b then 1 else 0) = n - lower j := by
    rw [sum_boole]
    have heq : (range n).filter (fun i => m * j ≤ a * i + b) = Ico (lower j) n := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      rw [← ceiling_le_iff ha hb (mem_Icc.mp hj).1]
      exact and_comm
    rw [heq, Nat.card_Ico]
    rfl
  have counting : floorSum n m a b = (∑ j ∈ Icc 1 u, (n - lower j)) := by
    unfold floorSum
    rw [sum_congr rfl row, sum_comm]
    exact sum_congr rfl column
  have sumLower : (∑ j ∈ Icc 1 u, lower j) = floorSum u a m (m - b + (a - 1)) := by
    have endpoints : Icc 1 u = Ico 1 (u + 1) := by ext j; simp
    rw [endpoints, sum_Ico_eq_sum_range]
    unfold floorSum
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i hi
    dsimp [lower]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm m (m * i), Nat.add_sub_assoc hb.le, Nat.add_assoc]
  have total : (∑ j ∈ Icc 1 u, (n - lower j)) + (∑ j ∈ Icc 1 u, lower j) = n * u := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _j ∈ Icc 1 u, n := sum_congr rfl fun j hj =>
        Nat.sub_add_cancel ((lower_le j hj).trans (Nat.sub_le n 1))
      _ = _ := by simp [Nat.card_Icc, Nat.mul_comm]
  omega

/-- The fuel bounds the current denominator and drops at each Euclidean step. -/
def fastFloorSum : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, n, m, a, b =>
    let r := a % m
    let s := b % m
    let base := (a / m) * (n * (n - 1) / 2) + n * (b / m)
    if n = 0 ∨ r = 0 then base
    else
      let u := (r * (n - 1) + s) / m
      base + (n * u - fastFloorSum fuel u r m (m - s + (r - 1)))

theorem fastFloorSum_correct (fuel n m a b : ℕ) (hm : 0 < m) (hf : m ≤ fuel) :
    fastFloorSum fuel n m a b = floorSum n m a b := by
  induction fuel generalizing n m a b with
  | zero => omega
  | succ fuel ih =>
    rw [fastFloorSum, floorSum_split _ _ _ _ hm]
    by_cases hn : n = 0
    · subst n
      simp [floorSum]
    · by_cases hr : a % m = 0
      · simp [hn, hr, floorSum, Nat.div_eq_of_lt (Nat.mod_lt b hm)]
      · simp only [hn, hr, or_self, if_false]
        rw [ih _ _ _ _ (Nat.pos_of_ne_zero hr) (by have := Nat.mod_lt a hm; omega)]
        rw [floorSum_transpose _ _ _ _ (Nat.pos_of_ne_zero hn)
          (Nat.pos_of_ne_zero hr) (Nat.mod_lt b hm)]

private theorem sign_pow (n : ℕ) : (-1 : ℤ) ^ n = 1 - 2 * ((n % 2 : ℕ) : ℤ) := by
  rw [neg_one_pow_eq_pow_mod_two]
  have h : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 2 <;> norm_num

private theorem term_eq (a m j : ℕ) :
    (-1 : ℤ) ^ (a * j / m) =
      1 - 2 * ((a * j / m : ℕ) : ℤ) + 4 * ((a * j / (2 * m) : ℕ) : ℤ) := by
  rw [sign_pow]
  have h := Nat.div_add_mod (a * j / m) 2
  rw [Nat.div_div_eq_div_mul, mul_comm m 2] at h
  omega

/-- Alternating floor signs computed from two ordinary floor sums. -/
def fastAlternating (a m : ℕ) : ℤ :=
  ((m - 1 : ℕ) : ℤ) - 2 * (fastFloorSum m m m a 0 : ℤ) +
    4 * (fastFloorSum (2 * m) m (2 * m) a 0 : ℤ)

theorem fastAlternating_correct (a m : ℕ) :
    fastAlternating a m = ∑ j ∈ Ico 1 m, (-1 : ℤ) ^ (a * j / m) := by
  by_cases hm : m = 0
  · subst m; simp [fastAlternating, fastFloorSum]
  have positive : 0 < m := Nat.pos_of_ne_zero hm
  have positive₂ : 0 < 2 * m := by omega
  have floor_eq (k : ℕ) : (∑ j ∈ Ico 1 m, a * j / k) = floorSum m k a 0 := by
    have split : insert 0 (Ico 1 m) = range m := by
      ext i
      simp only [mem_insert, mem_Ico, mem_range]
      omega
    unfold floorSum
    rw [← split, sum_insert (by simp)]
    simp
  unfold fastAlternating
  rw [fastFloorSum_correct _ _ _ _ _ positive le_rfl,
    fastFloorSum_correct _ _ _ _ _ positive₂ le_rfl]
  simp_rw [term_eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum,
    floor_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- Check the original upper-block inequality by Euclidean floor sums. -/
def Check (p : ℕ) : Prop :=
  0 ≤ 5 * (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
    fastAlternating a (p % a)) + 2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)

instance (p : ℕ) : Decidable (Check p) := by unfold Check; infer_instance

theorem check_iff (p : ℕ) :
    Check p ↔
      0 ≤ 5 * (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
        ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) +
      2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
  simp only [Check, fastAlternating_correct]

def Block (lo len : ℕ) : Prop :=
  ∀ i : Fin len, (lo + i.val).Prime → Check (lo + i.val)

instance (lo len : ℕ) : Decidable (Block lo len) := by unfold Block; infer_instance

theorem block_join {lo a b : ℕ} (left : Block lo a) (right : Block (lo + a) b) :
    Block lo (a + b) := by
  intro i hp
  by_cases small : i.val < a
  · exact left ⟨i.val, small⟩ hp
  · have shifted : lo + a + (i.val - a) = lo + i.val := by omega
    have bound : i.val - a < b := by have := i.isLt; omega
    have h := right ⟨i.val - a, bound⟩
    change (lo + a + (i.val - a)).Prime → Check (lo + a + (i.val - a)) at h
    rw [shifted] at h
    exact h hp

section FiniteCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem block_0 : Block 0 32 := by decide +kernel
private theorem block_32 : Block 32 32 := by decide +kernel
private theorem block_64 : Block 64 32 := by decide +kernel
private theorem block_96 : Block 96 32 := by decide +kernel
private theorem block_128 : Block 128 32 := by decide +kernel
private theorem block_160 : Block 160 32 := by decide +kernel
private theorem block_192 : Block 192 32 := by decide +kernel
private theorem block_224 : Block 224 32 := by decide +kernel
private theorem block_256 : Block 256 32 := by decide +kernel
private theorem block_288 : Block 288 32 := by decide +kernel
private theorem block_320 : Block 320 32 := by decide +kernel
private theorem block_352 : Block 352 32 := by decide +kernel
private theorem block_384 : Block 384 32 := by decide +kernel
private theorem block_416 : Block 416 32 := by decide +kernel
private theorem block_448 : Block 448 32 := by decide +kernel
private theorem block_480 : Block 480 32 := by decide +kernel
private theorem block_512 : Block 512 32 := by decide +kernel
private theorem block_544 : Block 544 32 := by decide +kernel
private theorem block_576 : Block 576 32 := by decide +kernel
private theorem block_608 : Block 608 32 := by decide +kernel
private theorem block_640 : Block 640 32 := by decide +kernel
private theorem block_672 : Block 672 32 := by decide +kernel
private theorem block_704 : Block 704 32 := by decide +kernel
private theorem block_736 : Block 736 32 := by decide +kernel
private theorem block_768 : Block 768 32 := by decide +kernel
private theorem block_800 : Block 800 32 := by decide +kernel
private theorem block_832 : Block 832 32 := by decide +kernel
private theorem block_864 : Block 864 32 := by decide +kernel
private theorem block_896 : Block 896 32 := by decide +kernel
private theorem block_928 : Block 928 32 := by decide +kernel
private theorem block_960 : Block 960 32 := by decide +kernel
private theorem block_992 : Block 992 32 := by decide +kernel

private theorem checked_blocks : Block 0 1024 :=
  (block_join (lo := 0) (a := 512) (b := 512)
  (block_join (lo := 0) (a := 256) (b := 256)
  (block_join (lo := 0) (a := 128) (b := 128)
  (block_join (lo := 0) (a := 64) (b := 64)
  (block_join (lo := 0) (a := 32) (b := 32)
  block_0 block_32) (block_join (lo := 64) (a := 32) (b := 32)
  block_64 block_96)) (block_join (lo := 128) (a := 64) (b := 64)
  (block_join (lo := 128) (a := 32) (b := 32)
  block_128 block_160) (block_join (lo := 192) (a := 32) (b := 32)
  block_192 block_224))) (block_join (lo := 256) (a := 128) (b := 128)
  (block_join (lo := 256) (a := 64) (b := 64)
  (block_join (lo := 256) (a := 32) (b := 32)
  block_256 block_288) (block_join (lo := 320) (a := 32) (b := 32)
  block_320 block_352)) (block_join (lo := 384) (a := 64) (b := 64)
  (block_join (lo := 384) (a := 32) (b := 32)
  block_384 block_416) (block_join (lo := 448) (a := 32) (b := 32)
  block_448 block_480)))) (block_join (lo := 512) (a := 256) (b := 256)
  (block_join (lo := 512) (a := 128) (b := 128)
  (block_join (lo := 512) (a := 64) (b := 64)
  (block_join (lo := 512) (a := 32) (b := 32)
  block_512 block_544) (block_join (lo := 576) (a := 32) (b := 32)
  block_576 block_608)) (block_join (lo := 640) (a := 64) (b := 64)
  (block_join (lo := 640) (a := 32) (b := 32)
  block_640 block_672) (block_join (lo := 704) (a := 32) (b := 32)
  block_704 block_736))) (block_join (lo := 768) (a := 128) (b := 128)
  (block_join (lo := 768) (a := 64) (b := 64)
  (block_join (lo := 768) (a := 32) (b := 32)
  block_768 block_800) (block_join (lo := 832) (a := 32) (b := 32)
  block_832 block_864)) (block_join (lo := 896) (a := 64) (b := 64)
  (block_join (lo := 896) (a := 32) (b := 32)
  block_896 block_928) (block_join (lo := 960) (a := 32) (b := 32)
  block_960 block_992)))))

end FiniteCheck

/-- The original upper-block inequality for all primes below 1024. -/
theorem upper_inequality_below_1024 (p : ℕ) (prime : p.Prime) (bound : p < 1024) :
    0 ≤ 5 * (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
      ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) +
    2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
  apply (check_iff p).mp
  have local_check := checked_blocks ⟨p, bound⟩
  simpa using local_check (by simpa using prime)

#print axioms fastFloorSum_correct
#print axioms upper_inequality_below_1024

end OMA.HardyFloorSum
