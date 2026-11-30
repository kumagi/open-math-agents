import FormalConjectures.OEIS.«113257»
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The A113257 prime sieve

Exact affine shifts, the finite-prime sieve and the density-zero theorem
formalize the argument in @Cortexyn's Left to Solve note #38886. The final
section checks proper-divisor and Fermat certificates for a bounded range.
-/

open Finset

namespace A113257Sieve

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

private theorem pow_equal {p : ℕ} [Fact p.Prime] (x : ZMod p) {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) (h : b ≡ c [MOD p - 1]) : x ^ b = x ^ c := by
  by_cases hx : x = 0
  · simp [hx, Nat.ne_of_gt hb, Nat.ne_of_gt hc]
  · have hf := ZMod.pow_card_sub_one_eq_one hx
    have red (e : ℕ) : x ^ e = x ^ (e % (p - 1)) := by
      conv_lhs => rw [← Nat.mod_add_div e (p - 1), pow_add, pow_mul, hf, one_pow, mul_one]
    rw [red b, red c, h]

private theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p q : ℕ) :
    (∑ j ∈ range (p * q), f j) = ∑ i ∈ range p, ∑ j ∈ range q, f (i * q + j) := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem sum_pow_translate (p : ℕ) [Fact p.Prime] (c : ZMod p) (e : ℕ) :
    (∑ i ∈ range p, (c + (i : ZMod p)) ^ e) = ∑ x : ZMod p, x ^ e := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have key (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv ((ZMod.finEquiv p).toEquiv.trans (Equiv.addLeft c)) _ _ (by
    intro i
    change (c + (i.val : ZMod p)) ^ e = (c + ZMod.finEquiv p i) ^ e
    rw [key])

private theorem sum_field_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) :
    (∑ x : ZMod p, x ^ e) = if (p - 1) ∣ e then -1 else 0 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨(↑), Units.val_injective⟩
  have h : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! (isUnit_iff_ne_zero (a := x))
  rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow (Nat.ne_of_gt he),
    add_zero, ← h, sum_map]
  simpa [φ, ZMod.card] using FiniteField.sum_pow_units (ZMod p) e

/-- Number of exponents in one exponent period that contribute a nonzero power sum. -/
def goodExponents (p : ℕ) : ℕ := ((range (p - 1)).filter (fun j => (p - 1) ∣ 2 * (j + 1) ^ 2)).card

/-- Shifting by `p * (p - 1)` translates the sequence by a nonzero constant modulo `p`. -/
theorem shift (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (a (n + p * (p - 1)) : ZMod p) = (a n : ZMod p) - (goodExponents p : ZMod p) := by
  set q := p - 1 with hq
  let L := p * q
  change (a (n + L) : ZMod p) = (a n : ZMod p) - (goodExponents p : ZMod p)
  rw [cast_sum p (n + L), sum_range_add, cast_sum p n]
  have hhead : (∑ j ∈ range n, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n + L - j) ^ 2)) =
      ∑ j ∈ range n, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j) ^ 2) := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    apply pow_equal _ (Nat.mul_pos (by decide) (pow_pos (by omega) _))
      (Nat.mul_pos (by decide) (pow_pos (by omega) _))
    rw [show n + L - j = n - j + p * q by dsimp [L]; omega]
    have h : n - j + p * q ≡ n - j [MOD q] := by simp [Nat.ModEq, Nat.add_mod]
    exact (Nat.ModEq.refl 2).mul (h.pow 2)
  rw [hhead, sub_eq_add_neg]
  congr 1
  have hforward : (∑ j ∈ range L, ((n + j + 1 : ℕ) : ZMod p) ^ (2 * (n + L - (n + j)) ^ 2)) =
      ∑ j ∈ range L, ((n + L - j : ℕ) : ZMod p) ^ (2 * (j + 1) ^ 2) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show n + (L - 1 - j) + 1 = n + L - j by omega,
      show n + L - (n + (L - 1 - j)) = j + 1 by omega]
  simp only [Nat.add_assoc] at hforward ⊢
  rw [hforward]
  change (∑ j ∈ range (p * q), ((n + p * q - j : ℕ) : ZMod p) ^ (2 * (j + 1) ^ 2)) = _
  rw [sum_blocks, sum_comm]
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hqcast : (q : ZMod p) = -1 := by
    rw [hq, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  calc
    _ = ∑ j ∈ range q, ∑ i ∈ range p, (((n + p * q - j : ℕ) : ZMod p) + (i : ZMod p)) ^
        (2 * (j + 1) ^ 2) := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hj hi
      have hij : i * q + j ≤ n + p * q := by
        have hm : (i + 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
        rw [Nat.add_mul, one_mul] at hm
        omega
      have hj' : j ≤ n + p * q := by omega
      have hbase : ((n + p * q - (i * q + j) : ℕ) : ZMod p) =
          ((n + p * q - j : ℕ) : ZMod p) + (i : ZMod p) := by
        simp only [Nat.cast_sub hij, Nat.cast_sub hj', Nat.cast_add, Nat.cast_mul, hqcast,
          ZMod.natCast_self, zero_mul, add_zero]
        ring
      have hmod : i * q + j + 1 ≡ j + 1 [MOD q] := by simp [Nat.ModEq, Nat.add_mod]
      rw [hbase]
      exact pow_equal _ (by positivity) (by positivity) ((Nat.ModEq.refl 2).mul (hmod.pow 2))
    _ = ∑ j ∈ range q, if q ∣ 2 * (j + 1)^2 then (-1 : ZMod p) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [sum_pow_translate, sum_field_pow _ _ (by positivity)]
    _ = _ := by
      rw [← sum_filter]
      simp [goodExponents, ← hq]

/-- The translation constant represents a nonzero element in the prime field. -/
theorem goodExponents_ne_zero (p : ℕ) [Fact p.Prime] : (goodExponents p : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  have hle : goodExponents p ≤ p - 1 := (card_filter_le _ _).trans_eq (card_range _)
  have hpos : 0 < goodExponents p := by
    apply card_pos.mpr
    refine ⟨p - 2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    rw [show p - 2 + 1 = p - 1 by omega, pow_two, ← mul_assoc]
    exact dvd_mul_left _ _
  intro h
  exact (Nat.not_dvd_of_pos_of_lt hpos (by omega)) ((ZMod.natCast_eq_zero_iff _ _).mp h)

/-- An arbitrary number of steps has the corresponding affine action on a residue. -/
theorem shift_mul (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (a (n + k * (p * (p - 1))) : ZMod p) = (a n : ZMod p) - (k : ZMod p) * goodExponents p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, shift, ih, Nat.cast_succ, add_mul, one_mul]
    ring

/-- Each residue occurs in exactly one of the prime-many phases of a step.
The step may be multiplied by any integer coprime to the prime. -/
theorem unique_phase (p : ℕ) [Fact p.Prime] (n step : ℕ) (hstep : ¬ p ∣ step) (r : ZMod p) :
    ∃! j : Fin p, (a (n + (j.val * step) * (p * (p - 1))) : ZMod p) = r := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let c : ZMod p := (step : ZMod p) * goodExponents p
  have hnon : c ≠ 0 := mul_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hstep)
    (goodExponents_ne_zero p)
  let j : ZMod p := ((a n : ZMod p) - r) / c
  have hval (x : ZMod p) : (x.val : ZMod p) = x := by
    rw [ZMod.natCast_val, ZMod.cast_id]
  have heq (k : ℕ) : (a (n + (k * step) * (p * (p - 1))) : ZMod p) =
      (a n : ZMod p) - (k : ZMod p) * c := by
    rw [shift_mul, Nat.cast_mul, mul_assoc]
  have hj : (a n : ZMod p) - j * c = r := by
    dsimp [j]
    rw [div_mul_cancel₀ _ hnon]
    ring
  refine ⟨⟨j.val, j.val_lt⟩, ?_, ?_⟩
  · change (a (n + (j.val * step) * (p * (p - 1))) : ZMod p) = r
    rw [heq, hval, hj]
  · intro k hk
    change (a (n + (k.val * step) * (p * (p - 1))) : ZMod p) = r at hk
    rw [heq] at hk
    have hcast : (k.val : ZMod p) = j := mul_right_cancel₀ hnon (by
      calc
        (k.val : ZMod p) * c = (a n : ZMod p) - ((a n : ZMod p) - k.val * c) := by ring
        _ = (a n : ZMod p) - ((a n : ZMod p) - j * c) := by rw [hk, hj]
        _ = j * c := by ring)
    apply Fin.ext
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt k.isLt] at hv

/-- A prime has an exact repeating divisibility pattern, with period `p^2 * (p-1)`. -/
theorem period (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (a (n + k * (p * (p * (p - 1)))) : ZMod p) = (a n : ZMod p) := by
  rw [← Nat.mul_assoc, shift_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul, sub_zero]


section FiniteSieve

open scoped Classical

/-- A shared period of the divisibility tests for a finite set of primes. -/
def sievePeriod (s : Finset ℕ) : ℕ := ∏ p ∈ s, p * (p * (p - 1))

/-- No element of `s` divides the value at `n`. -/
def passes (s : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ s, ¬ p ∣ a n

/-- The number of passing indices below `d`. -/
noncomputable def sieveCount (s : Finset ℕ) (d : ℕ) : ℕ := ((range d).filter (passes s)).card

private theorem passes_periodic (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n d : ℕ)
    (hd : sievePeriod s ∣ d) : passes s (n + d) ↔ passes s n := by
  have eq (p : ℕ) (hp : p ∈ s) : (a (n + d) : ZMod p) = (a n : ZMod p) := by
    let : Fact p.Prime := ⟨hs p hp⟩
    obtain ⟨k, rfl⟩ := (dvd_prod_of_mem (fun x : ℕ => x * (x * (x - 1))) hp).trans hd
    rw [Nat.mul_comm _ k, period]
  simp only [passes, ← ZMod.natCast_eq_zero_iff]
  exact forall₂_congr fun p hp => by rw [eq p hp]

private theorem sieve_count_period_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    sieveCount s (k * sievePeriod s) = k * sieveCount s (sievePeriod s) := by
  unfold sieveCount
  simp only [card_filter]
  rw [sum_blocks]
  calc
    _ = ∑ _i ∈ range k, ∑ n ∈ range (sievePeriod s), if passes s n then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro n _
      rw [Nat.add_comm, (passes_periodic s hs n _ (dvd_mul_left _ _))]
    _ = _ := by simp

private theorem count_good_phases {p : ℕ} [Fact p.Prime] (n P : ℕ) (hP : ¬p ∣ P) :
    (∑ i ∈ range p, if ¬p ∣ a (n + i * (P * (p * (p - 1)))) then 1 else 0) = p - 1 := by
  let bad (i : ℕ) := p ∣ a (n + i * (P * (p * (p - 1))))
  rw [← card_filter (fun i => ¬bad i)]
  obtain ⟨j, hj, hu⟩ := unique_phase p n P hP 0
  have filter_eq : (range p).filter bad = {j.val} := by
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, hd⟩
      exact congrArg Fin.val (hu ⟨i, hi⟩ (by
        change (a (n + (i * P) * (p * (p - 1))) : ZMod p) = 0
        rw [Nat.mul_assoc]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hd))
    · rintro rfl
      refine ⟨j.isLt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
      simpa only [Nat.mul_assoc] using hj
  have h := card_filter_add_card_filter_not (s := range p) bad
  rw [filter_eq, card_singleton, card_range] at h
  omega

/-- The full-period survivor count for any finite set of primes.
Dividing by `sievePeriod s` gives the product of `1 - 1/p` over `s`. -/
theorem sieve_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    sieveCount s (sievePeriod s) = ∏ p ∈ s, (p - 1) * (p * (p - 1)) := by
  induction s using Finset.induction_on_max with
  | empty =>
    rw [sieveCount, sievePeriod, prod_empty, prod_empty, card_filter]
    simp [passes]
  | insert p s hl ih =>
    have hpn : p ∉ s := fun hp => (Nat.lt_irrefl p) (hl p hp)
    have hp : p.Prime := hs p (mem_insert_self ..)
    have hsmall (q : ℕ) (hq : q ∈ s) : q.Prime := hs q (mem_insert_of_mem hq)
    let : Fact p.Prime := ⟨hp⟩
    let P := sievePeriod s
    let L := p * (p - 1)
    let D := P * L
    have hP : ¬p ∣ P := by
      intro hd
      obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      have hqpos := (hsmall q hq).pos
      have hq2 := (hsmall q hq).two_le
      have hqsmall := hl q hq
      have no1 := Nat.not_dvd_of_pos_of_lt hqpos hqsmall
      have no2 : ¬p ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rcases hp.dvd_mul.mp hdq with h | h
      · exact no1 h
      rcases hp.dvd_mul.mp h with h | h
      · exact no1 h
      · exact no2 h
    have hD : P ∣ D := dvd_mul_right _ _
    have hperiod : sievePeriod (insert p s) = p * D := by
      rw [sievePeriod, prod_insert hpn]
      change (p * L) * P = p * (P * L)
      ac_rfl
    have hcount : sieveCount (insert p s) (p * D) = (p - 1) * sieveCount s D := by
      unfold sieveCount
      rw [card_filter, sum_blocks, sum_comm]
      calc
        _ = ∑ n ∈ range D, if passes s n then p - 1 else 0 := by
          apply sum_congr rfl
          intro n _
          have hpass (i : ℕ) : passes (insert p s) (i * D + n) ↔
              (¬p ∣ a (n + i * D)) ∧ passes s n := by
            simp only [passes, forall_mem_insert, Nat.add_comm (i * D) n]
            exact and_congr_right (fun _ => passes_periodic s hsmall n _ (hD.trans (dvd_mul_left _ _)))
          simp only [hpass]
          by_cases h : passes s n
          · simp only [h, and_true, if_true]
            exact count_good_phases n P hP
          · simp [h]
        _ = _ := by
          rw [card_filter]
          simp only [mul_sum]
          apply sum_congr rfl
          intro n _
          by_cases h : passes s n <;> simp [h]
    rw [hperiod, hcount, show D = L * P by exact Nat.mul_comm ..,
      sieve_count_period_mul s hsmall L, ih hsmall, prod_insert hpn]
    rw [← Nat.mul_assoc]

end FiniteSieve

section Density

open scoped Classical Topology
open Filter

private theorem sieveRatio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (sieveCount s (sievePeriod s) : ℝ) / (sievePeriod s : ℝ) = ∏ p ∈ s, (1 - (1 : ℝ) / p) := by
  rw [sieve_count s hs, sievePeriod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have hp2 := (hs p hp).two_le
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]

private theorem arbitrarily_small_sieve (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ (sieveCount s (sievePeriod s) : ℝ) / (sievePeriod s : ℝ) < ε := by
  let reciprocal := Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1 : ℝ) / p)
  have hsum : Tendsto (fun K : ℕ => ∑ p ∈ range K, reciprocal p) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun p => Set.indicator_nonneg (fun q _ => by positivity) p)).mp not_summable_one_div_on_primes
  have hlim : Tendsto (fun K : ℕ => Real.exp (-(∑ p ∈ range K, reciprocal p))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
  obtain ⟨K, hK⟩ := (tendsto_order.mp hlim).2 ε hε |>.exists
  let s := (range K).filter Nat.Prime
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := (mem_filter.mp hp).2
  refine ⟨s, hs, ?_⟩
  rw [sieveRatio s hs]
  calc
    _ ≤ ∏ p ∈ s, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).one_lt.le
        exact sub_nonneg.mpr (div_le_one_of_le₀ hpR (by positivity))
      · intro p _
        exact Real.one_sub_le_exp_neg _
    _ = Real.exp (-(∑ p ∈ range K, reciprocal p)) := by
      rw [← Real.exp_sum, ← sum_neg_distrib, sum_filter]
      congr 1
      apply sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [reciprocal, hp]
    _ < ε := hK

private theorem index_le_value (n : ℕ) : n ≤ a n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have ht : n ^ 2 ≤ a n := by
    have eq : (n ^ 2) ^ ((n - n + 1) ^ 2) = n ^ 2 := by simp
    rw [← eq]
    unfold a
    exact single_le_sum (f := fun i => (i ^ 2) ^ ((n - i + 1)^2)) (fun i _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨hn, le_rfl⟩ : n ∈ Icc 1 n)
  exact (le_self_pow₀ hn (by decide : (2 : ℕ) ≠ 0)).trans ht

/-- The count of prime values at indices below `N`. -/
def primeCount (N : ℕ) : ℕ := ((range N).filter fun n => (a n).Prime).card

/-- Count prime values in the interval starting at m of length N. -/
def primeIntervalCount (m N : ℕ) : ℕ := ((range N).filter fun n => (a (m+n)).Prime).card

noncomputable def sieveIntervalCount (s : Finset ℕ) (m N : ℕ) : ℕ :=
  ((range N).filter fun n => passes s (m+n)).card

theorem primeIntervalCount_zero (N : ℕ) : primeIntervalCount 0 N = primeCount N := by
  simp only [primeIntervalCount, primeCount, Nat.zero_add]

private theorem sieveIntervalCount_zero (s : Finset ℕ) (N : ℕ) :
    sieveIntervalCount s 0 N = sieveCount s N := by
  simp only [sieveIntervalCount, sieveCount, Nat.zero_add]

private theorem primeIntervalCount_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (m N M : ℕ) (hM : ∀ p ∈ s, p < M) :
    primeIntervalCount m N ≤ sieveIntervalCount s m N + (M-m) := by
  unfold primeIntervalCount sieveIntervalCount
  have hsub : (range N).filter (fun n => (a (m+n)).Prime) ⊆ (range N).filter (fun n => passes s (m+n)) ∪ range (M-m) := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    simp only [mem_union, mem_filter, mem_range] at hn ⊢
    by_cases hm : n < M-m
    · exact Or.inr hm
    · refine Or.inl ⟨hn, fun p hps hdvd => ?_⟩
      rcases hp.eq_one_or_self_of_dvd p hdvd with h | h
      · exact (hs p hps).ne_one h
      · have hlt := (index_le_value (m+n)).trans_lt (h ▸ hM p hps)
        exact hm (by omega)
  have hc := Finset.card_union_le ((range N).filter (fun n => passes s (m+n))) (range (M-m))
  rw [card_range] at hc
  exact (card_le_card hsub).trans hc

private theorem primeCount_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N M : ℕ)
    (hM : ∀ p ∈ s, p < M) : primeCount N ≤ sieveCount s N + M := by
  simpa only [primeIntervalCount_zero, sieveIntervalCount_zero, Nat.sub_zero] using primeIntervalCount_le s hs 0 N M hM

/-- The natural density of the prime-valued indices of A113257 is zero. -/
theorem prime_density_zero : Tendsto (fun N : ℕ => (primeCount N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun l hl => Eventually.of_forall (fun N => hl.trans_le (by positivity)), ?_⟩
  intro ε hε
  obtain ⟨s, hs, hratio⟩ := arbitrarily_small_sieve (ε / 2) (by positivity)
  let P := sievePeriod s
  let S := sieveCount s P
  let M := (∑ p ∈ s, p) + 1
  have hM (p : ℕ) (hp : p ∈ s) : p < M :=
    Nat.lt_succ_of_le (single_le_sum (f := id) (fun p _ => Nat.zero_le p) hp)
  have hP : 0 < P := by
    apply prod_pos
    intro p hp
    have hp2 := (hs p hp).two_le
    exact Nat.mul_pos (hs p hp).pos (Nat.mul_pos (hs p hp).pos (by omega))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((S + M : ℕ) : ℝ) / (ε / 2))
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hPN : N ≤ (N / P + 1) * P := by
    have := Nat.mod_lt N hP
    have := Nat.mod_add_div N P
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / P) P]
    omega
  have hS : sieveCount s N ≤ (N / P + 1) * S := by
    rw [← sieve_count_period_mul s hs (N / P + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono hPN))
  have hq : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / P :=
    (le_div_iff₀ (by exact_mod_cast hP)).mpr (by exact_mod_cast Nat.div_mul_le_self N P)
  have herror : (((S + M : ℕ) : ℝ) / N) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    have hN₀' := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hN₀
    have hc : (N₀ : ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    nlinarith
  calc
    _ ≤ (((N / P + 1) * S + M : ℕ) : ℝ) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact_mod_cast (primeCount_le s hs N M hM).trans (Nat.add_le_add_right hS M)
    _ ≤ ((N : ℝ) / P * S + ↑(S + M)) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (S : ℝ))]
    _ = (S : ℝ) / P + ↑(S + M) / N := by
      field_simp [ne_of_gt hNpos, show (P : ℝ) ≠ 0 by exact_mod_cast hP.ne']
    _ < ε := by
      change (S : ℝ) / P < ε / 2 at hratio
      linarith

end Density


section Quantitative

open scoped Classical

/-- The period of the sieve through M is at most 64^M. -/
theorem sievePeriod_le_sixtyfour_pow (M : ℕ) :
    sievePeriod (Nat.primesBelow (M + 1)) ≤ 64 ^ M := by
  calc
    _ ≤ ∏ p ∈ Nat.primesBelow (M + 1), p ^ 3 := by
      unfold sievePeriod
      apply prod_le_prod'
      intro p _
      calc p * (p * (p - 1)) ≤ p * (p * p) := by gcongr; exact Nat.sub_le p 1
           _ = p ^ 3 := by ring
    _ = (primorial M) ^ 3 := by
      rw [Finset.prod_pow, primorial]
      rfl
    _ ≤ (4 ^ M) ^ 3 := Nat.pow_le_pow_left (primorial_le_four_pow M) _
    _ = (64 : ℕ) ^ M := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private theorem reciprocalFactoredProduct (s : Finset ℕ) :
    Summable (fun m : Nat.factoredNumbers s => (m.val : ℝ)⁻¹) ∧
      (∑' m : Nat.factoredNumbers s, (m.val : ℝ)⁻¹) =
        (∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹))⁻¹ := by
  let f : ℕ → ℝ := fun m => (m : ℝ)⁻¹
  have fone : f 1 = 1 := by simp [f]
  have fmul {m n : ℕ} (_ : m.Coprime n) : f (m * n) = f m * f n := by simp [f, mul_comm]
  have inverse_lt (p : ℕ) (hp : p.Prime) : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have local_summable {p : ℕ} (hp : p.Prime) :
      Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
    rw [summable_norm_iff]
    simp only [f, Nat.cast_pow, ← inv_pow]
    exact summable_geometric_of_lt_one (by positivity) (inverse_lt p hp)
  obtain ⟨hsNorm, hs⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    fone fmul local_summable s
  have euler : (∑' m : Nat.factoredNumbers s, f m) =
      (∏ p ∈ s with p.Prime, (1 - (p : ℝ)⁻¹))⁻¹ := by
    rw [hs.tsum_eq, ← Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    simp only [f, Nat.cast_pow, ← inv_pow]
    exact tsum_geometric_of_lt_one (by positivity) (inverse_lt p ((mem_filter.mp hp).2))
  exact ⟨hsNorm.of_norm, euler⟩

private theorem full_survivor_ratio_le (M : ℕ) (hM : 0 < M) :
    (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℝ)⁻¹)) ≤
      1 / Real.log (M + 1 : ℕ) := by
  let f : ℕ → ℝ := fun m => (m : ℝ)⁻¹
  have ⟨hsNorm, euler⟩ := reciprocalFactoredProduct (range (M + 1))
  rw [← Nat.smoothNumbers_eq_factoredNumbers] at hsNorm euler
  change Summable (fun m : Nat.smoothNumbers (M + 1) => f m) at hsNorm
  change (∑' m : Nat.smoothNumbers (M + 1), f m) =
    (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℝ)⁻¹))⁻¹ at euler
  let inclusion : (↥(Icc 1 M : Finset ℕ)) ↪ Nat.smoothNumbers (M + 1) :=
    ⟨fun i => ⟨i.val, Nat.mem_smoothNumbers_of_lt
      (by have := (mem_Icc.mp i.2).1; omega)
      (Nat.lt_succ_of_le (mem_Icc.mp i.2).2)⟩,
      fun _ _ h => Subtype.ext (congrArg (fun j : Nat.smoothNumbers (M + 1) => j.val) h)⟩
  have lower : (harmonic M : ℝ) ≤ ∑' m : Nat.smoothNumbers (M + 1), f m := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    calc
      _ = ∑ i : ↥(Icc 1 M : Finset ℕ), f i.val := by
        change _ = ∑ i ∈ (Icc 1 M).attach, f i.val
        rw [Finset.sum_attach]
      _ = ∑ j ∈ (Finset.univ.map inclusion), f j.val := by rw [Finset.sum_map]; rfl
      _ ≤ _ := hsNorm.sum_le_tsum _ (fun _ _ => by positivity)
  have plog : 0 < Real.log (M + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  have positive : 0 < ∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℝ)⁻¹) :=
    prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt))
  apply (le_div_iff₀ plog).mpr
  calc
    _ ≤ (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℝ)⁻¹)) *
        (∏ p ∈ Nat.primesBelow (M + 1), (1 - (p : ℝ)⁻¹))⁻¹ :=
      mul_le_mul_of_nonneg_left ((log_add_one_le_harmonic M).trans (euler ▸ lower)) positive.le
    _ = 1 := mul_inv_cancel₀ positive.ne'

/-- An explicit upper bound using any positive cutoff for the divisibility sieve. -/
theorem primeCount_le_of_cutoff (N M : ℕ) (hM : 0 < M) :
    (primeCount N : ℝ) ≤ (M + 1 : ℕ) + ((N : ℝ) + (64 : ℝ) ^ M) / Real.log (M + 1 : ℕ) := by
  let s := Nat.primesBelow (M + 1)
  let P := sievePeriod s
  let S := sieveCount s P
  let rho := ∏ p ∈ s, (1 - (p : ℝ)⁻¹)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hcut (p : ℕ) (hp : p ∈ s) : p < M + 1 := (Nat.mem_primesBelow.mp hp).1
  have hP : 0 < P := by
    unfold P sievePeriod
    apply prod_pos
    intro p hp
    exact Nat.mul_pos (hs p hp).pos
      (Nat.mul_pos (hs p hp).pos (Nat.sub_pos_of_lt (hs p hp).one_lt))
  have full : (S : ℝ) / P = rho := by
    simpa only [one_div, S, P, rho] using sieveRatio s hs
  have full' : (S : ℝ) = (P : ℝ) * rho := by
    simpa only [mul_comm] using
      (div_eq_iff (by exact_mod_cast hP.ne' : (P : ℝ) ≠ 0)).mp full
  have hPN : N ≤ (N / P + 1) * P := by
    have := Nat.mod_lt N hP
    have := Nat.mod_add_div N P
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / P) P]
    omega
  have hS : sieveCount s N ≤ (N / P + 1) * S := by
    rw [← sieve_count_period_mul s hs (N / P + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono hPN))
  have rhoN : 0 ≤ rho := by rw [← full]; positivity
  have hscale : ((N / P : ℕ) + 1 : ℕ) * P ≤ N + P := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N P) P
  have hlog : 0 < Real.log (M + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  calc
    _ ≤ (((N / P + 1) * S + (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (primeCount_le s hs N (M + 1) hcut).trans (Nat.add_le_add_right hS _)
    _ = (M + 1 : ℕ) + (((N / P + 1 : ℕ) * P : ℕ) : ℝ) * rho := by
      push_cast
      rw [full']
      ring
    _ ≤ (M + 1 : ℕ) + ((N : ℝ) + (P : ℝ)) * rho := by
      gcongr
      exact_mod_cast hscale
    _ ≤ (M + 1 : ℕ) + ((N : ℝ) + (64 : ℝ)^M) / Real.log (M + 1 : ℕ) := by
      rw [div_eq_mul_one_div]
      gcongr
      · exact_mod_cast sievePeriod_le_sixtyfour_pow M
      · exact full_survivor_ratio_le M hM

/-- Taking M = floor(log base 64 of N) gives the explicit log-log sieve bound. -/
theorem primeCount_le_logarithmic_cutoff (N : ℕ) (hN : 64 ≤ N) :
    (primeCount N : ℝ) ≤ (Nat.log 64 N + 1 : ℕ) +
      2 * (N : ℝ) / Real.log (Nat.log 64 N + 1 : ℕ) := by
  let M := Nat.log 64 N
  have hM : 0 < M := Nat.log_pos (by norm_num) hN
  have hlog : 0 < Real.log (M + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  have pow_le : (64 : ℝ)^M ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 64 (show N ≠ 0 by omega)
  refine (primeCount_le_of_cutoff N M hM).trans ?_
  gcongr
  linarith

/-- For N at least 64^5, the number of prime-valued indices below N is at
most 6N divided by log log N. -/
theorem primeCount_le_loglog (N : ℕ) (hN : 64 ^ 5 ≤ N) :
    (primeCount N : ℝ) ≤ 6 * (N : ℝ) / Real.log (Real.log N) := by
  let M := Nat.log 64 N
  have hm : 5 ≤ M := Nat.le_log_of_pow_le (by norm_num) hN
  have hN₁ : 64 ≤ N := (by norm_num : 64 ≤ 64 ^ 5).trans hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have logNpos : 1 < Real.log N := (Real.lt_log_iff_exp_lt hNpos).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast (show 3 ≤ N by omega)))
  have loglog_pos : 0 < Real.log (Real.log N) := Real.log_pos logNpos
  have logMpos : 0 < Real.log (M + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  have log64 : Real.log 64 ≤ 6 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    have h := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    norm_num at h
    norm_num only [Nat.cast_ofNat]
    linarith
  have hsmall : (N : ℝ) < (64 : ℝ) ^ (M + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 64) (by norm_num) N
  have logN_le : Real.log N ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
    calc
      _ ≤ Real.log ((64 : ℝ)^(M + 1)) := Real.log_le_log hNpos hsmall.le
      _ = ((M + 1 : ℕ) : ℝ) * Real.log 64 := Real.log_pow _ _
      _ ≤ _ := by
        have hM6 : (6 : ℝ) ≤ (M + 1 : ℕ) := by
          exact_mod_cast (show 6 ≤ M + 1 by omega)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (log64.trans hM6) (by positivity)
  have compare_logs : Real.log (Real.log N) ≤ 2 * Real.log (M + 1 : ℕ) := by
    calc
      _ ≤ Real.log (((M + 1 : ℕ) : ℝ) ^ 2) :=
        Real.log_le_log (zero_lt_one.trans logNpos) logN_le
      _ = _ := by rw [Real.log_pow]; norm_num
  have exp_bound (m : ℕ) : m + 1 ≤ 8^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      omega
  have msquare : (M + 1)^2 ≤ N := by
    calc
      _ ≤ (8^M : ℕ)^2 := Nat.pow_le_pow_left (exp_bound M) 2
      _ = (64 : ℕ)^M := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      _ ≤ N := Nat.pow_log_le_self 64 (by omega)
  have hfirst : ((M + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / Real.log (Real.log N) := by
    apply (le_div_iff₀ loglog_pos).mpr
    have hmpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hmpos
    have hcompare : Real.log (Real.log N) ≤ 2 * ((M + 1 : ℕ) : ℝ) := by linarith
    have hprod := mul_le_mul_of_nonneg_left hcompare hmpos.le
    have msquare' : (((M + 1 : ℕ) : ℝ))^2 ≤ N := by exact_mod_cast msquare
    nlinarith
  have hsecond : 2 * (N : ℝ) / Real.log (M + 1 : ℕ) ≤
      4 * (N : ℝ) / Real.log (Real.log N) := by
    apply (div_le_div_iff₀ logMpos loglog_pos).mpr
    have h := mul_le_mul_of_nonneg_left compare_logs (by positivity : 0 ≤ 2 * (N : ℝ))
    linarith
  calc
    _ ≤ ((M + 1 : ℕ) : ℝ) + 2 * (N : ℝ) / Real.log (M + 1 : ℕ) :=
      primeCount_le_logarithmic_cutoff N hN₁
    _ ≤ 2 * (N : ℝ) / Real.log (Real.log N) +
        4 * (N : ℝ) / Real.log (Real.log N) := add_le_add hfirst hsecond
    _ = _ := by ring

open Filter Asymptotics in
open scoped Topology in
/-- The number of prime-valued indices is O(N / log log N). -/
theorem primeCount_isBigO_loglog :
    (fun N : ℕ => (primeCount N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log (Real.log N)) := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_ge_atTop (64 ^ 5 : ℕ)] with N hN
  have bound := primeCount_le_loglog N hN
  have hnonneg : 0 ≤ (N : ℝ) / Real.log (Real.log N) := by
    have h := (show (0 : ℝ) ≤ primeCount N by positivity).trans bound
    rw [mul_div_assoc] at h
    exact nonneg_of_mul_nonneg_right h (by norm_num)
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (primeCount N)),
    Real.norm_of_nonneg hnonneg, mul_div_assoc] using bound

end Quantitative

section JointDivisibility

open scoped Classical

/-- The simultaneous divisibility test for a finite prime set. -/
def hitsAll (s : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ s, p ∣ a n

/-- Count the indices below N at which all the primes divide the term. -/
noncomputable def hitCount (s : Finset ℕ) (N : ℕ) : ℕ := ((range N).filter (hitsAll s)).card

/-- Simultaneous residue conditions, each at its own offset. -/
def matchesShifted (s : Finset ℕ) (offset target : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ s, (a (n + offset p) : ZMod p) = (target p : ZMod p)

/-- The count of starts satisfying every shifted residue condition. -/
noncomputable def shiftedCount (s : Finset ℕ) (offset target : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((range N).filter (matchesShifted s offset target)).card

private theorem shifted_periodic (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (offset target : ℕ → ℕ) (n d : ℕ) (hd : sievePeriod s ∣ d) :
    matchesShifted s offset target (n+d) ↔ matchesShifted s offset target n := by
  unfold matchesShifted
  apply forall₂_congr
  intro p hp
  let : Fact p.Prime := ⟨hs p hp⟩
  obtain ⟨k, rfl⟩ := (dvd_prod_of_mem (fun x : ℕ => x * (x * (x-1))) hp).trans hd
  rw [show n + (p*(p*(p-1)))*k + offset p =
    (n + offset p)+k*(p*(p*(p-1))) by ac_rfl, period]

private theorem shifted_count_period_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (offset target : ℕ → ℕ) (k : ℕ) :
    shiftedCount s offset target (k*sievePeriod s) =
      k*shiftedCount s offset target (sievePeriod s) := by
  unfold shiftedCount
  simp only [card_filter]
  rw [sum_blocks]
  calc
    _ = ∑ _i ∈ range k, ∑ n ∈ range (sievePeriod s), if matchesShifted s offset target n then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro n _
      rw [Nat.add_comm, (shifted_periodic s hs offset target n _ (dvd_mul_left _ _))]
    _ = _ := by simp

private theorem count_target_phases {p : ℕ} [Fact p.Prime] (n P : ℕ) (hP : ¬p ∣ P) (r : ZMod p) :
    (∑ i ∈ range p,
      if (a (n+i*(P*(p*(p-1)))) : ZMod p) = r then (1 : ℕ) else 0) = 1 := by
  let hit (i : ℕ) := (a (n+i*(P*(p*(p-1)))) : ZMod p) = r
  obtain ⟨j, hj, hu⟩ := unique_phase p n P hP r
  have hh : (range p).filter hit = {j.val} := by
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, h⟩
      refine congrArg Fin.val (hu ⟨i, hi⟩ ?_)
      simpa only [hit, Nat.mul_assoc] using h
    · rintro rfl
      exact ⟨j.isLt, by simpa only [hit, Nat.mul_assoc] using hj⟩
  change (∑ i ∈ range p, if hit i then 1 else 0) = 1
  rw [← card_filter, hh, card_singleton]

/-- Every tuple of prescribed prime residues occurs equally often in a full
period, even when the primes are tested at different offsets. -/
theorem shifted_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (offset target : ℕ → ℕ) :
    shiftedCount s offset target (sievePeriod s) = ∏ p ∈ s, p*(p-1) := by
  induction s using Finset.induction_on_max with
  | empty =>
    rw [shiftedCount, sievePeriod, prod_empty, prod_empty, card_filter]
    simp [matchesShifted]
  | insert p s hl ih =>
    have hpn : p ∉ s := fun hp => (Nat.lt_irrefl p) (hl p hp)
    have hp : p.Prime := hs p (mem_insert_self ..)
    have hsmall (q : ℕ) (hq : q ∈ s) : q.Prime := hs q (mem_insert_of_mem hq)
    let : Fact p.Prime := ⟨hp⟩
    let P := sievePeriod s
    let L := p * (p - 1)
    let D := P * L
    have hP : ¬p ∣ P := by
      intro hd
      obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      have hqpos := (hsmall q hq).pos
      have hq2 := (hsmall q hq).two_le
      have hqsmall := hl q hq
      have no1 := Nat.not_dvd_of_pos_of_lt hqpos hqsmall
      have no2 : ¬p ∣ q - 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rcases hp.dvd_mul.mp hdq with h | h
      · exact no1 h
      rcases hp.dvd_mul.mp h with h | h
      · exact no1 h
      · exact no2 h
    have hD : P ∣ D := dvd_mul_right _ _
    have hperiod : sievePeriod (insert p s) = p * D := by
      rw [sievePeriod, prod_insert hpn]
      change (p * L) * P = p * (P * L)
      ac_rfl
    have hcount : shiftedCount (insert p s) offset target (p * D) = shiftedCount s offset target D := by
      unfold shiftedCount
      rw [card_filter, sum_blocks, sum_comm, card_filter]
      apply sum_congr rfl
      intro n _
      have hhit (i : ℕ) : matchesShifted (insert p s) offset target (i * D + n) ↔
          (a ((n + offset p) + i * D) : ZMod p) = (target p : ZMod p) ∧ matchesShifted s offset target n := by
        simp only [matchesShifted, forall_mem_insert]
        rw [show i * D + n + offset p = (n + offset p) + i * D by ac_rfl]
        exact and_congr_right (fun _ => by
          change matchesShifted s offset target (i * D + n) ↔ matchesShifted s offset target n
          rw [Nat.add_comm]
          exact shifted_periodic s hsmall offset target n _ (hD.trans (dvd_mul_left _ _)))
      simp only [hhit]
      by_cases h : matchesShifted s offset target n
      · simp only [h, and_true, if_true]
        exact count_target_phases (n + offset p) P hP (target p)
      · simp [h]
    rw [hperiod, hcount, show D = L * P by exact Nat.mul_comm ..,
      shifted_count_period_mul s hsmall offset target L, ih hsmall, prod_insert hpn]


/-- Each system of shifted congruences has a solution in the first full period. -/
theorem exists_shift_match (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (offset target : ℕ → ℕ) :
    ∃ n < sievePeriod s, matchesShifted s offset target n := by
  have hprod : 0 < ∏ p ∈ s, p*(p-1) := by
    apply prod_pos
    intro p hp
    exact Nat.mul_pos (hs p hp).pos (Nat.sub_pos_of_lt (hs p hp).one_lt)
  rw [← shifted_count s hs offset target] at hprod
  obtain ⟨n, hn⟩ := card_pos.mp hprod
  exact ⟨n, mem_range.mp (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩

/-- For each length k, a whole arithmetic progression of starts gives
consecutive composite values. The period is the product of the prime periods
for any k distinct primes, and the first start is below twice that period. -/
theorem composite_blocks_from_primes {k : ℕ} (p : Fin k ↪ ℕ) (hp : ∀ i, (p i).Prime) :
    let T := sievePeriod (univ.map p)
    ∃ n, 0 < T ∧ T ≤ n ∧ n < 2*T ∧
      ∀ j i : ℕ, i < k → ¬ (a (n+j*T+i)).Prime := by
  let s : Finset ℕ := univ.map p
  let T := sievePeriod s
  have hs (q : ℕ) (hq : q ∈ s) : q.Prime := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact hp i
  let offset (q : ℕ) : ℕ := if h : ∃ i, p i = q then h.choose.val else 0
  have hoff (i : Fin k) : offset (p i) = i.val := by
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    change (if h : ∃ j, p j = p i then h.choose.val else 0) = i.val
    rw [dif_pos h]
    exact congrArg Fin.val (p.injective h.choose_spec)
  obtain ⟨n, hn, hmatch⟩ := exists_shift_match s hs offset (fun _ => 0)
  have hT : 0 < T := by
    unfold T sievePeriod
    exact prod_pos fun q hq => Nat.mul_pos (hs q hq).pos
      (Nat.mul_pos (hs q hq).pos (Nat.sub_pos_of_lt (hs q hq).one_lt))
  have hk : n + T < 2*T := by change n < T at hn; omega
  change ∃ n, 0 < T ∧ T ≤ n ∧ n < 2*T ∧
    ∀ j i : ℕ, i < k → ¬ (a (n+j*T+i)).Prime
  refine ⟨n+T, hT, by omega, hk, ?_⟩
  intro j i hi
  let I : Fin k := ⟨i, hi⟩
  have hmem : p I ∈ s := mem_map.mpr ⟨I, mem_univ _, rfl⟩
  have hdvdT : p I * (p I * (p I - 1)) ∣ T :=
    dvd_prod_of_mem (fun q : ℕ => q*(q*(q-1))) hmem
  have hqT : p I < T := by
    have hprod : p I < p I*(p I*(p I-1)) := by
      have hq := (hp I).two_le
      have hinside : p I ≤ p I*(p I-1) := by
        simpa using Nat.mul_le_mul_left (p I) (show 1 ≤ p I-1 by omega)
      have hinner : 1 < p I*(p I-1) := by omega
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hinner (hp I).pos
    exact hprod.trans_le (Nat.le_of_dvd hT hdvdT)
  have hshift := (shifted_periodic s hs offset (fun _ => 0) n
    ((j+1)*T) (dvd_mul_left T (j+1))).mpr hmatch (p I) hmem
  have hdvd : p I ∣ a (n+T+j*T+i) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [hoff I, show I.val = i from rfl, Nat.cast_zero, Nat.add_mul,
      Nat.one_mul, Nat.add_comm (j*T) T, ← Nat.add_assoc] using hshift
  have hpg : p I < a (n+T+j*T+i) :=
    (show p I < n+T+j*T+i by omega).trans_le (index_le_value _)
  intro hprime
  exact hpg.ne ((hprime.dvd_iff_eq (hp I).ne_one).mp hdvd).symm

/-- Arbitrarily long composite blocks recur at all starts in an arithmetic progression. -/
theorem composite_blocks (k : ℕ) :
    ∃ n T : ℕ, 0 < T ∧ T ≤ n ∧ n < 2*T ∧
      ∀ j i : ℕ, i < k → ¬ (a (n+j*T+i)).Prime := by
  have hInf : Set.Infinite {p : ℕ | p.Prime} := Nat.infinite_setOfPred_prime
  let : Infinite {p : ℕ // p.Prime} := hInf.to_subtype
  let e := Infinite.natEmbedding {p : ℕ // p.Prime}
  let f : Fin k ↪ ℕ := (Fin.valEmbedding.trans e).trans (Function.Embedding.subtype _)
  have hf (i : Fin k) : (f i).Prime := (e i.val).property
  obtain ⟨n, hn⟩ := composite_blocks_from_primes f hf
  exact ⟨n, sievePeriod (univ.map f), hn⟩

private theorem shifted_count_zero (s : Finset ℕ) (N : ℕ) :
    shiftedCount s (fun _ => 0) (fun _ => 0) N = hitCount s N := by
  have h : matchesShifted s (fun _ => 0) (fun _ => 0) = hitsAll s := by
    funext n
    apply propext
    simp [matchesShifted, hitsAll, ZMod.natCast_eq_zero_iff]
  rw [shiftedCount, hitCount, h]

/-- The simultaneous multiples in one full period have density the
reciprocal of the product of the tested primes. -/
theorem hit_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    hitCount s (sievePeriod s) = ∏ p ∈ s, p*(p-1) := by
  simpa only [shifted_count_zero] using shifted_count s hs (fun _ => 0) (fun _ => 0)

/-- Uniform discrepancy for simultaneous residue conditions with independent offsets. -/
theorem shifted_count_remainder (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (offset target : ℕ → ℕ) (N : ℕ) :
    let d := ∏ p ∈ s, p
    |(shiftedCount s offset target N : ℝ) - (N : ℝ) / d| ≤
      ((∏ p ∈ s, p*(p-1) : ℕ) : ℝ) := by
  let d := ∏ p ∈ s, p
  let P := sievePeriod s
  let A := shiftedCount s offset target P
  have hd : 0 < d := prod_pos fun p hp => (hs p hp).pos
  have hP : 0 < P := by
    unfold P sievePeriod
    exact prod_pos fun p hp =>
      Nat.mul_pos (hs p hp).pos (Nat.mul_pos (hs p hp).pos (Nat.sub_pos_of_lt (hs p hp).one_lt))
  have hprod : P = d * A := by
    change sievePeriod s = d * shiftedCount s offset target (sievePeriod s)
    rw [shifted_count s hs offset target, sievePeriod, ← prod_mul_distrib]
  let q := N / P
  have lowerSize : q * P ≤ N := Nat.div_mul_le_self _ _
  have upperSize : N ≤ (q + 1) * P := by
    have := Nat.mod_lt N hP
    have := Nat.mod_add_div N P
    dsimp only [q]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / P) P]
    omega
  have lower : q * A ≤ shiftedCount s offset target N := by
    rw [← shifted_count_period_mul s hs offset target q]
    exact card_le_card (filter_subset_filter _ (range_mono lowerSize))
  have upper : shiftedCount s offset target N ≤ (q + 1) * A := by
    rw [← shifted_count_period_mul s hs offset target (q + 1)]
    exact card_le_card (filter_subset_filter _ (range_mono upperSize))
  have hpR : (P : ℝ) = (d : ℝ) * (A : ℝ) := by exact_mod_cast hprod
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have loR : (q : ℝ) * A ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ hdR).mpr
    rw [mul_assoc, mul_comm (A : ℝ) (d : ℝ), ← hpR]
    exact_mod_cast lowerSize
  have hiR : (N : ℝ) / d ≤ ((q : ℝ) + 1) * A := by
    apply (div_le_iff₀ hdR).mpr
    rw [mul_assoc, mul_comm (A : ℝ) (d : ℝ), ← hpR]
    exact_mod_cast upperSize
  have hl : (q : ℝ) * A ≤ (shiftedCount s offset target N : ℝ) := by exact_mod_cast lower
  have hu : (shiftedCount s offset target N : ℝ) ≤ ((q : ℝ) + 1) * A := by exact_mod_cast upper
  have ha : (A : ℝ) = ((∏ p ∈ s, p*(p-1) : ℕ) : ℝ) := by
    unfold A P
    rw [shifted_count s hs offset target]
  apply abs_le.mpr
  constructor <;> linarith [mul_add (A : ℝ) (q : ℝ) 1]

private theorem product_le_square (s : Finset ℕ) :
    (∏ p ∈ s, p*(p-1)) ≤ (∏ p ∈ s, p)^2 := by
  rw [← Finset.prod_pow]
  exact prod_le_prod' fun p _ =>
    (Nat.mul_le_mul_left p (Nat.sub_le p 1)).trans_eq (pow_two p).symm

/-- Over an arbitrary initial segment the discrepancy in the joint
divisibility count is at most the square of the product of tested primes. -/
theorem hit_count_remainder (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N : ℕ) :
    let d := ∏ p ∈ s, p
    |(hitCount s N : ℝ) - (N : ℝ) / d| ≤ (d : ℝ)^2 := by
  have h := shifted_count_remainder s hs (fun _ => 0) (fun _ => 0) N
  simp only [shifted_count_zero] at h
  exact h.trans (by exact_mod_cast product_le_square s)

/-- The same remainder bound for a squarefree modulus in every interval. -/
theorem squarefree_interval_remainder {d : ℕ} (hd : Squarefree d) (M N : ℕ) :
    |(((range N).filter (fun n => d ∣ a (M+n))).card : ℝ) - (N : ℝ) / d| ≤ (d : ℝ)^2 := by
  have prime (p : ℕ) (hp : p ∈ d.primeFactors) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  have product := Nat.prod_primeFactors_of_squarefree hd
  have eq (n : ℕ) : hitsAll d.primeFactors n ↔ d ∣ a n := by
    constructor
    · intro h
      by_cases hz : a n = 0
      · simp [hz]
      have sub : d.primeFactors ⊆ (a n).primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨prime p hp, h p hp, hz⟩
      exact product ▸ (Nat.prod_primeFactors_dvd_iff hz).mpr sub
    · intro h p hp
      exact (Nat.dvd_of_mem_primeFactors hp).trans h
  have transfer (n : ℕ) :
      matchesShifted d.primeFactors (fun _ => M) (fun _ => 0) n ↔ d ∣ a (M+n) := by
    rw [← eq]
    simp [matchesShifted, hitsAll, ZMod.natCast_eq_zero_iff, Nat.add_comm n M]
  have hc := shifted_count_remainder d.primeFactors prime (fun _ => M) (fun _ => 0) N
  have hp : ((∏ p ∈ d.primeFactors, p*(p-1) : ℕ) : ℝ) ≤ (d : ℝ)^2 := by
    exact_mod_cast (product_le_square d.primeFactors).trans_eq (congrArg (·^2) product)
  apply le_trans _ hp
  simpa only [shiftedCount, transfer, product] using hc

/-- The periodic count gives a d^2 remainder for every squarefree modulus d. -/
theorem squarefree_divisor_count_remainder {d : ℕ} (hd : Squarefree d) (N : ℕ) :
    |(((range N).filter (fun n => d ∣ a n)).card : ℝ) - (N : ℝ) / d| ≤ (d : ℝ)^2 := by
  simpa only [Nat.zero_add] using squarefree_interval_remainder hd 0 N

end JointDivisibility

section SquareWeights

open scoped Classical

/-- The positive squarefree integers at most the level. -/
def squarefreeUpTo (z : ℕ) : Finset ℕ := (Icc 1 z).filter Squarefree

/-- The quadratic main term attached to a choice of Selberg weights. -/
noncomputable def sieveQuadratic (z : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ squarefreeUpTo z, ∑ e ∈ squarefreeUpTo z, w d * w e / (Nat.lcm d e : ℝ)

/-- Squaring the divisor sum and using the joint remainder bounds gives
a Selberg inequality for any weights with the indicated support and size. -/
private theorem primeIntervalCount_le_of_square_weights_moment (m N z : ℕ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hone : w 1 = 1)
    (hsize : ∀ d ∈ squarefreeUpTo z, |w d| ≤ C) :
    (primeIntervalCount m N : ℝ) ≤
      (z + 1 - m : ℕ) + (N : ℝ) * sieveQuadratic z w + C^2 * (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 := by
  let V := squarefreeUpTo z
  let s := Nat.primesBelow (z + 1)
  let W (n : ℕ) := ∑ d ∈ V, if d ∣ a (m+n) then w d else 0
  have hv (d : ℕ) (hd : d ∈ V) : 1 ≤ d ∧ d ≤ z ∧ Squarefree d := by
    obtain ⟨hi, hsq⟩ := mem_filter.mp hd
    obtain ⟨hl, hr⟩ := mem_Icc.mp hi
    exact ⟨hl, hr, hsq⟩
  have hw (n : ℕ) (hn : passes s (m+n)) : W n = 1 := by
    unfold W
    rw [sum_eq_single 1]
    · simp [hone]
    · intro d hd hne
      apply if_neg
      intro hdvd
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpz := (Nat.le_of_dvd (by have := (hv d hd).1; omega) hpd).trans (hv d hd).2.1
      apply hn p (Nat.mem_primesBelow.mpr ⟨by omega, hp⟩)
      exact hpd.trans hdvd
    · intro h
      exact (h (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩)).elim
  have hupper : (sieveIntervalCount s m N : ℝ) ≤ ∑ n ∈ range N, W n ^ 2 := by
    rw [sieveIntervalCount, card_filter, Nat.cast_sum]
    apply sum_le_sum
    intro n _
    by_cases h : passes s (m+n)
    · simp only [h, if_true, Nat.cast_one, hw n h, one_pow, le_rfl]
    · simp only [h, if_false, Nat.cast_zero]
      exact sq_nonneg _
  let A (l : ℕ) := (((range N).filter fun n => l ∣ a (m+n)).card : ℝ)
  have expand : (∑ n ∈ range N, W n ^ 2) =
      ∑ d ∈ V, ∑ e ∈ V, (w d * w e) * A (Nat.lcm d e) := by
    have selector (n d e : ℕ) :
        (if d ∣ a (m+n) then w d else 0) * (if e ∣ a (m+n) then w e else 0) =
          if Nat.lcm d e ∣ a (m+n) then w d * w e else 0 := by
      simp only [Nat.lcm_dvd_iff]
      by_cases hd : d ∣ a (m+n) <;> by_cases he : e ∣ a (m+n) <;> simp [hd, he]
    simp only [pow_two, W, sum_mul_sum, selector]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    dsimp only [A]
    rw [card_filter, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    by_cases h : Nat.lcm d e ∣ a (m+n) <;> simp [h]
  have point (d : ℕ) (hd : d ∈ V) (e : ℕ) (he : e ∈ V) :
      (w d * w e) * A (Nat.lcm d e) ≤
        (N : ℝ) * (w d * w e / (Nat.lcm d e : ℝ)) + C^2 * (d : ℝ)^2 * (e : ℝ)^2 := by
    let l := Nat.lcm d e
    have hdSq := (hv d hd).2.2
    have heSq := (hv e he).2.2
    have hsq : Squarefree l := by
      apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hdSq.ne_zero heSq.ne_zero)
      intro p
      rw [Nat.factorization_lcm hdSq.ne_zero heSq.ne_zero, Finsupp.sup_apply]
      exact sup_le (hdSq.natFactorization_le_one p) (heSq.natFactorization_le_one p)
    have hrem : |A l - (N : ℝ) / l| ≤ (l : ℝ)^2 :=
      squarefree_interval_remainder hsq m N
    have hm : l ≤ d * e :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hdSq.ne_zero)
        (Nat.pos_of_ne_zero heSq.ne_zero)) (Nat.lcm_dvd_mul d e)
    have hmR : (l : ℝ) ≤ (d : ℝ)*(e : ℝ) := by exact_mod_cast hm
    have hwD := hsize d hd
    have hwE := hsize e he
    change (w d * w e) * A l ≤ (N : ℝ) * (w d * w e / (l : ℝ)) + C^2*(d : ℝ)^2*(e : ℝ)^2
    calc
      _ = (N : ℝ) * (w d * w e / (l : ℝ)) + (w d * w e) * (A l - (N : ℝ) / l) := by
        ring
      _ ≤ (N : ℝ) * (w d * w e / (l : ℝ)) +
          |(w d * w e) * (A l - (N : ℝ) / l)| := add_le_add le_rfl (le_abs_self _)
      _ ≤ _ := by
        rw [abs_mul, abs_mul, ← show C*C*((d : ℝ)*(e : ℝ))^2 = C^2*(d : ℝ)^2*(e : ℝ)^2 by ring]
        have hrem' := hrem.trans (pow_le_pow_left₀ (by positivity) hmR 2)
        gcongr
  have errorSum : (∑ d ∈ V, ∑ e ∈ V, C^2*(d : ℝ)^2*(e : ℝ)^2) =
       C^2*(∑ d ∈ V, (d : ℝ)^2)^2 := by
    conv_rhs =>
      arg 2
      rw [pow_two, sum_mul_sum]
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    conv_rhs => rw [mul_sum]
    apply sum_congr rfl
    intro e he
    ring
  have bounds : (∑ d ∈ V, ∑ e ∈ V, (w d * w e) * A (Nat.lcm d e)) ≤
      (N : ℝ) * sieveQuadratic z w + C^2*(∑ d ∈ V, (d : ℝ)^2)^2 := by
    calc
      _ ≤ ∑ d ∈ V, ∑ e ∈ V,
          ((N : ℝ) * (w d * w e / (Nat.lcm d e : ℝ)) + C^2*(d : ℝ)^2*(e : ℝ)^2) :=
        sum_le_sum fun d hd => sum_le_sum fun e he => point d hd e he
      _ = _ := by
        have hsum : (∑ d ∈ V, ∑ e ∈ V, (N : ℝ) * (w d * w e / (Nat.lcm d e : ℝ))) =
            (N : ℝ) * sieveQuadratic z w := by simp [sieveQuadratic, V, mul_sum]
        simp only [sum_add_distrib, hsum, errorSum]
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hslt (p : ℕ) (hp : p ∈ s) : p < z + 1 := (Nat.mem_primesBelow.mp hp).1
  have hprime := primeIntervalCount_le s hs m N (z + 1) hslt
  have hprimeR : (primeIntervalCount m N : ℝ) ≤ (sieveIntervalCount s m N : ℝ) + (z + 1 - m : ℕ) := by exact_mod_cast hprime
  rw [expand] at hupper
  linarith [hupper.trans bounds]

private theorem primeCount_le_of_square_weights_moment (N z : ℕ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hone : w 1 = 1)
    (hsize : ∀ d ∈ squarefreeUpTo z, |w d| ≤ C) :
    (primeCount N : ℝ) ≤
      (z + 1 : ℕ) + (N : ℝ) * sieveQuadratic z w + C^2 * (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 := by
  simpa only [primeIntervalCount_zero, Nat.sub_zero] using primeIntervalCount_le_of_square_weights_moment 0 N z hz w C hC hone hsize


private theorem primeIntervalCount_le_of_square_weights_uniform (m N z : ℕ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hone : w 1 = 1)
    (hsize : ∀ d ∈ squarefreeUpTo z, |w d| ≤ C) :
    (primeIntervalCount m N : ℝ) ≤ (z + 1 - m : ℕ) + (N : ℝ) * sieveQuadratic z w + C^2*(z : ℝ)^6 := by
  have hcard : (squarefreeUpTo z).card ≤ z := by
    unfold squarefreeUpTo
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hsum : (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2) ≤ (z : ℝ)^3 := by
    calc
      _ ≤ ∑ _d ∈ squarefreeUpTo z, (z : ℝ)^2 := by
        apply sum_le_sum
        intro d hd
        have hle := (mem_Icc.mp (mem_filter.mp hd).1).2
        exact pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hle) 2
      _ = ((squarefreeUpTo z).card : ℝ)*(z : ℝ)^2 := by simp [nsmul_eq_mul]
      _ ≤ (z : ℝ)*(z : ℝ)^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  apply (primeIntervalCount_le_of_square_weights_moment m N z hz w C hC hone hsize).trans
  have hm := pow_le_pow_left₀ (show 0 ≤ ∑ d ∈ squarefreeUpTo z, (d : ℝ)^2 by positivity) hsum 2
  rw [show (z : ℝ)^6 = ((z : ℝ)^3)^2 by ring]
  gcongr

private theorem primeCount_le_of_square_weights_uniform (N z : ℕ) (hz : 1 ≤ z)
    (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hone : w 1 = 1)
    (hsize : ∀ d ∈ squarefreeUpTo z, |w d| ≤ C) :
    (primeCount N : ℝ) ≤ (z + 1 : ℕ) + (N : ℝ) * sieveQuadratic z w + C^2*(z : ℝ)^6 := by
  simpa only [primeIntervalCount_zero, Nat.sub_zero] using primeIntervalCount_le_of_square_weights_uniform 0 N z hz w C hC hone hsize

/-- Selberg inequality for weights bounded by their divisor index. -/
theorem primeCount_le_of_square_weights (N z : ℕ) (hz : 1 ≤ z) (w : ℕ → ℝ)
    (hone : w 1 = 1) (hsize : ∀ d ∈ squarefreeUpTo z, |w d| ≤ d) :
    (primeCount N : ℝ) ≤
      (z + 1 : ℕ) + (N : ℝ) * sieveQuadratic z w + (z : ℝ)^8 := by
  have h (d : ℕ) (hd : d ∈ squarefreeUpTo z) : |w d| ≤ (z : ℝ) := by
    exact (hsize d hd).trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).2)
  simpa only [← pow_add, show 2+6 = 8 by decide] using
    primeCount_le_of_square_weights_uniform N z hz w (z : ℝ) (Nat.cast_nonneg z) hone h

end SquareWeights

section SelbergOptimization

open scoped Classical ArithmeticFunction.Moebius

private theorem mem_squarefreeUpTo {z d : ℕ} :
    d ∈ squarefreeUpTo z ↔ 1 ≤ d ∧ d ≤ z ∧ Squarefree d := by
  simp [squarefreeUpTo, and_assoc]

private theorem mem_squarefreeUpTo_of_dvd {z d n : ℕ}
    (hn : n ∈ squarefreeUpTo z) (hd : d ∣ n) : d ∈ squarefreeUpTo z := by
  obtain ⟨_, hle, hsq⟩ := mem_squarefreeUpTo.mp hn
  exact mem_squarefreeUpTo.mpr
    ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hsq.ne_zero),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hd).trans hle,
      hsq.squarefree_of_dvd hd⟩

private theorem moebius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

private theorem moebius_interval {z r t : ℕ} (ht : t ∈ squarefreeUpTo z) (hr : 0 < r) :
    (∑ d ∈ (squarefreeUpTo z).filter (fun d => r ∣ d ∧ d ∣ t), (μ (t / d) : ℝ)) =
      if t = r then 1 else 0 := by
  by_cases hrt : r ∣ t
  · obtain ⟨k, rfl⟩ := hrt
    have ht0 := (mem_squarefreeUpTo.mp ht).2.2.ne_zero
    have hk : k ≠ 0 := by exact fun h => ht0 (by simp [h])
    have hmul : (r * k = r) ↔ k = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hr (h.trans (Nat.mul_one r).symm)
      · rintro rfl
        simp
    simp only [hmul]
    rw [← moebius_divisor_sum]
    symm
    refine sum_bij (fun q _ => r * (k / q)) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := (Nat.mem_divisors.mp hq).1
      have hdiv : r * (k / q) ∣ r * k :=
        Nat.mul_dvd_mul_left r (Nat.div_dvd_of_dvd hq')
      exact mem_filter.mpr ⟨mem_squarefreeUpTo_of_dvd ht hdiv, dvd_mul_right r _, hdiv⟩
    · intro q₁ hq₁ q₂ hq₂ h
      have hq1' := (Nat.mem_divisors.mp hq₁).1
      have hq2' := (Nat.mem_divisors.mp hq₂).1
      have he := Nat.eq_of_mul_eq_mul_left hr h
      have h1 : k / (k / q₁) = q₁ := Nat.div_div_self hq1' hk
      have h2 : k / (k / q₂) = q₂ := Nat.div_div_self hq2' hk
      rw [← h1, ← h2, he]
    · intro d hd
      obtain ⟨_, ⟨j, rfl⟩, hdvd⟩ := mem_filter.mp hd
      have hj : j ∣ k := Nat.dvd_of_mul_dvd_mul_left hr hdvd
      refine ⟨k / j, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hj, hk⟩, ?_⟩
      rw [Nat.div_div_self hj hk]
    · intro q hq
      have hq' := (Nat.mem_divisors.mp hq).1
      rw [Nat.mul_div_mul_left _ _ hr, Nat.div_div_self hq' hk]
  · have he : t ≠ r := fun h => hrt (h ▸ dvd_refl r)
    rw [if_neg he, sum_eq_zero]
    intro d hd
    exact (hrt ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2)).elim

private noncomputable def invertedWeights (z : ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * ∑ t ∈ (squarefreeUpTo z).filter (fun t => d ∣ t), (μ (t / d) : ℝ) * u t

private theorem invertedWeights_sum {z r : ℕ} (hr : r ∈ squarefreeUpTo z) (u : ℕ → ℝ) :
    (∑ d ∈ (squarefreeUpTo z).filter (fun d => r ∣ d), invertedWeights z u d / d) = u r := by
  have hpos := (mem_squarefreeUpTo.mp hr).1
  calc
    _ = ∑ d ∈ (squarefreeUpTo z).filter (fun d => r ∣ d),
        ∑ t ∈ (squarefreeUpTo z).filter (fun t => d ∣ t), (μ (t / d) : ℝ) * u t := by
      apply sum_congr rfl
      intro d hd
      have hnd : (d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp (mem_squarefreeUpTo.mp (mem_filter.mp hd).1).1)
      simp [invertedWeights, hnd]
    _ = ∑ t ∈ squarefreeUpTo z,
        (∑ d ∈ (squarefreeUpTo z).filter (fun d => r ∣ d ∧ d ∣ t), (μ (t / d) : ℝ)) * u t := by
      have move (d : ℕ) : (if r ∣ d then
          ∑ t ∈ squarefreeUpTo z, if d ∣ t then (μ (t / d) : ℝ) * u t else 0 else 0) =
          ∑ t ∈ squarefreeUpTo z, if r ∣ d ∧ d ∣ t then (μ (t / d) : ℝ) * u t else 0 := by
        by_cases h : r ∣ d <;> simp [h]
      simp only [sum_filter, sum_mul, move]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro d _
      by_cases h : r ∣ d ∧ d ∣ t <;> simp [h]
    _ = u r := by
      rw [sum_eq_single r]
      · simp [moebius_interval hr hpos]
      · intro t ht htr
        simp [moebius_interval ht hpos, htr]
      · exact fun h => (h hr).elim

/-- Totient summation diagonalizes the square-weight main term. -/
theorem sieveQuadratic_eq_totient_sum (z : ℕ) (w : ℕ → ℝ) :
    sieveQuadratic z w =
      ∑ r ∈ squarefreeUpTo z, (r.totient : ℝ) *
        (∑ d ∈ (squarefreeUpTo z).filter (fun d => r ∣ d), w d / d)^2 := by
  let V := squarefreeUpTo z
  let v (d : ℕ) := w d / (d : ℝ)
  have point (d : ℕ) (hd : d ∈ V) (e : ℕ) (he : e ∈ V) :
      w d * w e / (Nat.lcm d e : ℝ) =
        ∑ r ∈ V, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (v d * v e) else 0 := by
    have hd0 := (mem_squarefreeUpTo.mp hd).2.2.ne_zero
    have he0 := (mem_squarefreeUpTo.mp he).2.2.ne_zero
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he0
    have hlR : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hd0 he0
    have hg : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have hV : V.filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
      ext r
      rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · exact fun h => ⟨h.2, Nat.gcd_ne_zero_left hd0⟩
      · exact fun h => ⟨mem_squarefreeUpTo_of_dvd hd h.1.1, h.1⟩
    calc
      _ = (d.gcd e : ℝ) * (v d * v e) := by
        dsimp [v]
        field_simp
        linear_combination -(w d * w e) * hg
      _ = (∑ r ∈ (d.gcd e).divisors, (r.totient : ℝ)) * (v d * v e) := by
        rw [← Nat.cast_sum, Nat.sum_totient]
      _ = _ := by
        rw [← hV, sum_mul, sum_filter]
  calc
    _ = ∑ d ∈ V, ∑ e ∈ V, ∑ r ∈ V,
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (v d * v e) else 0 := by
      apply sum_congr rfl
      intro d hd
      exact sum_congr rfl (point d hd)
    _ = ∑ r ∈ V, ∑ d ∈ V, ∑ e ∈ V,
        if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (v d * v e) else 0 := by
      rw [show (∑ d ∈ V, ∑ e ∈ V, ∑ r ∈ V,
          if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (v d * v e) else 0) =
          ∑ d ∈ V, ∑ r ∈ V, ∑ e ∈ V,
            if r ∣ d ∧ r ∣ e then (r.totient : ℝ) * (v d * v e) else 0 from
          sum_congr rfl fun _ _ => sum_comm]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [pow_two, sum_filter, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : r ∣ d <;> by_cases he : r ∣ e <;> simp [hd, he, v]

/-- The normalizing sum for the explicit Selberg weights. -/
noncomputable def selbergMass (z : ℕ) : ℝ :=
  ∑ r ∈ squarefreeUpTo z, (r.totient : ℝ)⁻¹

private theorem selbergMass_pos {z : ℕ} (hz : 1 ≤ z) : 0 < selbergMass z := by
  have hone : 1 ∈ squarefreeUpTo z :=
    mem_squarefreeUpTo.mpr ⟨le_rfl, hz, squarefree_one⟩
  have h := single_le_sum (f := fun r : ℕ => (r.totient : ℝ)⁻¹)
    (fun r _ => by positivity) hone
  have h' : 1 ≤ selbergMass z := by simpa [selbergMass, Nat.totient_one] using h
  linarith

private noncomputable def selbergCoordinates (z r : ℕ) : ℝ :=
  (μ r : ℝ) / ((r.totient : ℝ) * selbergMass z)

private theorem selbergCoordinates_abs {z r : ℕ} (hz : 1 ≤ z)
    (hr : r ∈ squarefreeUpTo z) :
    |selbergCoordinates z r| = (r.totient : ℝ)⁻¹ / selbergMass z := by
  have hmu : |(μ r : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (mem_squarefreeUpTo.mp hr).2.2
  have hG := selbergMass_pos hz
  rw [selbergCoordinates, abs_div, hmu, abs_of_nonneg (by positivity)]
  ring

private theorem sum_abs_selbergCoordinates {z : ℕ} (hz : 1 ≤ z) :
    (∑ r ∈ squarefreeUpTo z, |selbergCoordinates z r|) = 1 := by
  calc
    _ = ∑ r ∈ squarefreeUpTo z, (r.totient : ℝ)⁻¹ / selbergMass z :=
      sum_congr rfl fun _ hr => selbergCoordinates_abs hz hr
    _ = 1 := by
      rw [← sum_div]
      exact div_self (selbergMass_pos hz).ne'

private theorem moebius_real_sq {r : ℕ} (hr : Squarefree r) : (μ r : ℝ)^2 = 1 := by
  exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr

private theorem selbergWeight_one {z : ℕ} (hz : 1 ≤ z) :
    invertedWeights z (selbergCoordinates z) 1 = 1 := by
  have hG := selbergMass_pos hz
  rw [invertedWeights]
  simp only [Nat.cast_one, one_mul, one_dvd, filter_true, Nat.div_one]
  calc
    _ = ∑ r ∈ squarefreeUpTo z, (r.totient : ℝ)⁻¹ / selbergMass z := by
      apply sum_congr rfl
      intro r hr
      rw [selbergCoordinates, mul_div_assoc', ← pow_two, moebius_real_sq (mem_squarefreeUpTo.mp hr).2.2]
      ring
    _ = 1 := by rw [← sum_div]; exact div_self hG.ne'

private theorem selbergWeight_abs {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |invertedWeights z (selbergCoordinates z) d| ≤ (d : ℝ) := by
  let V := squarefreeUpTo z
  let T := V.filter (fun r => d ∣ r)
  have bound : |∑ r ∈ T, (μ (r / d) : ℝ) * selbergCoordinates z r| ≤ 1 := by
    calc
      _ ≤ ∑ r ∈ T, |(μ (r / d) : ℝ) * selbergCoordinates z r| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ T, |selbergCoordinates z r| := by
        apply sum_le_sum
        intro r _
        have hmu : |(μ (r / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
        rw [abs_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hmu (abs_nonneg (selbergCoordinates z r))
      _ ≤ ∑ r ∈ V, |selbergCoordinates z r| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => abs_nonneg _
      _ = 1 := sum_abs_selbergCoordinates hz
  rw [invertedWeights, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg d)


/-- A block of squarefree multiples has enough mass in its divisor complements. -/
private theorem selbergMass_multiple_charge (z d : ℕ) :
    (d : ℝ) * (∑ r ∈ (squarefreeUpTo z).filter (fun r => d ∣ r),
      (r.totient : ℝ)⁻¹) ≤ selbergMass z := by
  classical
  by_cases hd0 : d = 0
  · subst d
    simp only [Nat.cast_zero, zero_mul, selbergMass]
    positivity
  let V := squarefreeUpTo z
  let multiples := V.filter (fun r => d ∣ r)
  let pairs := multiples ×ˢ d.divisors
  let out : ℕ × ℕ → ℕ := fun q => (q.1 / d) * (d / q.2)
  have product (r e : ℕ) (hr : r ∈ multiples) (he : e ∈ d.divisors) :
      out (r,e) * e = r := by
    dsimp [out]
    rw [Nat.mul_assoc, Nat.div_mul_cancel (Nat.mem_divisors.mp he).1,
      Nat.div_mul_cancel (mem_filter.mp hr).2]
  have contained (q : ℕ × ℕ) (hq : q ∈ pairs) : out q ∈ V := by
    obtain ⟨hr,he⟩ := mem_product.mp hq
    refine mem_squarefreeUpTo_of_dvd (mem_filter.mp hr).1 ?_
    exact ⟨q.2, (product q.1 q.2 hr he).symm⟩
  have gcdValue (q : ℕ × ℕ) (hq : q ∈ pairs) : (out q).gcd d = d / q.2 := by
    obtain ⟨hr,he⟩ := mem_product.mp hq
    have hp := (mem_filter.mp hr).2
    have hsq := (mem_squarefreeUpTo.mp (mem_filter.mp hr).1).2.2
    have he' := (Nat.mem_divisors.mp he).1
    have hsq' : Squarefree ((q.1 / d) * d) := by rwa [Nat.div_mul_cancel hp]
    exact Nat.gcd_mul_of_coprime_of_dvd (Nat.coprime_of_squarefree_mul hsq')
      (Nat.div_dvd_of_dvd he')
  have unique : Set.InjOn out (↑pairs : Set (ℕ × ℕ)) := by
    intro q hq r hr eq
    have ge : d / q.2 = d / r.2 := by rw [← gcdValue q hq, ← gcdValue r hr, eq]
    have qd := (Nat.mem_divisors.mp (mem_product.mp hq).2).1
    have rd := (Nat.mem_divisors.mp (mem_product.mp hr).2).1
    have qe : q.2 = r.2 := by
      rw [← Nat.div_div_self qd hd0, ge, Nat.div_div_self rd hd0]
    apply Prod.ext _ qe
    calc
      q.1 = out q * q.2 := (product _ _ (mem_product.mp hq).1 (mem_product.mp hq).2).symm
      _ = out r * r.2 := by rw [eq, qe]
      _ = r.1 := product _ _ (mem_product.mp hr).1 (mem_product.mp hr).2
  have term (r e : ℕ) (hr : r ∈ multiples) (he : e ∈ d.divisors) :
      ((out (r,e)).totient : ℝ)⁻¹ = (e.totient : ℝ) * (r.totient : ℝ)⁻¹ := by
    have hprod := product r e hr he
    have hsr := (mem_squarefreeUpTo.mp (mem_filter.mp hr).1).2.2
    have hsout : Squarefree (out (r,e) * e) := hprod.symm ▸ hsr
    have hφ : r.totient = (out (r,e)).totient * e.totient := by
      exact (congrArg Nat.totient hprod.symm).trans
        (Nat.totient_mul (Nat.coprime_of_squarefree_mul hsout))
    have hePos : (e.totient : ℝ) ≠ 0 := by
      have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hd0 (Nat.mem_divisors.mp he).1
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero he0)).ne'
    have hoPos : ((out (r,e)).totient : ℝ) ≠ 0 := by
      have h := (mem_squarefreeUpTo.mp (contained (r,e) (mem_product.mpr ⟨hr,he⟩))).1
      exact_mod_cast (Nat.totient_pos.mpr h).ne'
    rw [hφ, Nat.cast_mul]
    field_simp
  calc
    _ = ∑ r ∈ multiples, (d : ℝ) * (r.totient : ℝ)⁻¹ := by rw [mul_sum]
    _ = ∑ q ∈ pairs, ((out q).totient : ℝ)⁻¹ := by
      rw [Finset.sum_product]
      apply sum_congr rfl
      intro r hr
      rw [show (∑ e ∈ d.divisors, ((out (r,e)).totient : ℝ)⁻¹) =
          ∑ e ∈ d.divisors, (e.totient : ℝ) * (r.totient : ℝ)⁻¹ from
        sum_congr rfl (fun e he => term r e hr he), ← sum_mul, ← Nat.cast_sum, Nat.sum_totient]
    _ = ∑ x ∈ pairs.image out, (x.totient : ℝ)⁻¹ := by rw [Finset.sum_image unique]
    _ ≤ selbergMass z := by
      unfold selbergMass
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hx => by obtain ⟨q,hq,rfl⟩ := mem_image.mp hx; exact contained q hq)
        (fun _ _ _ => by positivity)

/-- The explicitly optimized Selberg weights have magnitude at most one. -/
private theorem selbergWeight_abs_one {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |invertedWeights z (selbergCoordinates z) d| ≤ 1 := by
  let D := (squarefreeUpTo z).filter (fun r => d ∣ r)
  have hG := selbergMass_pos hz
  have h : |∑ r ∈ D, (μ (r / d) : ℝ) * selbergCoordinates z r| ≤
      (∑ r ∈ D, (r.totient : ℝ)⁻¹) / selbergMass z := by
    calc
      _ ≤ ∑ r ∈ D, |(μ (r / d) : ℝ) * selbergCoordinates z r| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ D, (r.totient : ℝ)⁻¹ / selbergMass z := by
        apply sum_le_sum
        intro r hr
        have hmu : |(μ (r / d) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
        rw [abs_mul, ← selbergCoordinates_abs hz (mem_filter.mp hr).1]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = _ := by rw [← sum_div]
  rw [invertedWeights, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hG).mpr
  simpa [D] using selbergMass_multiple_charge z d

private theorem selbergQuadratic_inv_mass {z : ℕ} (hz : 1 ≤ z) :
    sieveQuadratic z (invertedWeights z (selbergCoordinates z)) = (selbergMass z)⁻¹ := by
  have hG := selbergMass_pos hz
  rw [sieveQuadratic_eq_totient_sum]
  calc
    _ = ∑ r ∈ squarefreeUpTo z, (r.totient : ℝ)⁻¹ / (selbergMass z)^2 := by
      apply sum_congr rfl
      intro r hr
      have ht : (r.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (mem_squarefreeUpTo.mp hr).1).ne'
      rw [invertedWeights_sum hr, selbergCoordinates, div_pow,
        moebius_real_sq (mem_squarefreeUpTo.mp hr).2.2]
      field_simp
    _ = _ := by
      rw [← sum_div]
      change selbergMass z / (selbergMass z)^2 = (selbergMass z)⁻¹
      field_simp

/-- The explicit finite Selberg weights bound the prime count in terms of their normalizing sum. -/
theorem primeCount_le_of_selbergMass (N z : ℕ) (hz : 1 ≤ z) :
    (primeCount N : ℝ) ≤ (z + 1 : ℕ) + (N : ℝ) / selbergMass z + (z : ℝ)^8 := by
  have h := primeCount_le_of_square_weights N z hz (invertedWeights z (selbergCoordinates z))
    (selbergWeight_one hz) (fun d _ => selbergWeight_abs hz d)
  rwa [selbergQuadratic_inv_mass hz, ← div_eq_mul_inv] at h

private def squarefreeRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private theorem squarefree_squarefreeRadical (n : ℕ) : Squarefree (squarefreeRadical n) := by
  unfold squarefreeRadical
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

private theorem reciprocal_radical_fiber_le (z r : ℕ) (hr : r ∈ squarefreeUpTo z) :
    (∑ n ∈ (Icc 1 z).filter (fun n => squarefreeRadical n = r), (n : ℝ)⁻¹) ≤ (r.totient : ℝ)⁻¹ := by
  let F := (Icc 1 z).filter (fun n => squarefreeRadical n = r)
  let f : ℕ → ℝ := fun m => (m : ℝ)⁻¹
  have hr0 : r ≠ 0 := (mem_squarefreeUpTo.mp hr).2.2.ne_zero
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  have rdvd (n : ↥F) : r ∣ n.val := by
    rw [← (mem_filter.mp n.property).2]
    exact Nat.prod_primeFactors_dvd _
  have factored (n : ↥F) : n.val / r ∈ Nat.factoredNumbers r.primeFactors := by
    have hn : n.val ≠ 0 := (Nat.pos_iff_ne_zero.mp (mem_Icc.mp (mem_filter.mp n.property).1).1)
    have hdiv := Nat.div_dvd_of_dvd (rdvd n)
    apply Nat.mem_factoredNumbers_of_primeFactors_subset
      (Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hn)))
    have hpf : r.primeFactors = n.val.primeFactors := by
      have h := congrArg Nat.primeFactors (mem_filter.mp n.property).2
      simpa only [squarefreeRadical, Nat.primeFactors_prod_primeFactors] using h.symm
    exact hpf ▸ Nat.primeFactors_mono hdiv hn
  let inclusion : (↥F) ↪ Nat.factoredNumbers r.primeFactors :=
    ⟨fun n => ⟨n.val / r, factored n⟩, fun n m h => by
      apply Subtype.ext
      have he := congrArg (fun j : Nat.factoredNumbers r.primeFactors => j.val) h
      change n.val / r = m.val / r at he
      rw [← Nat.div_mul_cancel (rdvd n), ← Nat.div_mul_cancel (rdvd m), he]⟩
  obtain ⟨hsNorm, euler⟩ := reciprocalFactoredProduct r.primeFactors
  rw [filter_true_of_mem (fun _ hp => Nat.prime_of_mem_primeFactors hp)] at euler
  change (∑' m : Nat.factoredNumbers r.primeFactors, f m) =
    (∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ at euler
  have hphi : (r.totient : ℝ) = (r : ℝ) * ∏ p ∈ r.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors r)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using h
  calc
    _ = ∑ n : ↥F, (n.val : ℝ)⁻¹ := by
      change _ = ∑ n ∈ F.attach, (n.val : ℝ)⁻¹
      exact (Finset.sum_attach F (fun n : ℕ => (n : ℝ)⁻¹)).symm
    _ = (r : ℝ)⁻¹ * ∑ n : ↥F, f (n.val / r) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      dsimp only [f]
      rw [Nat.cast_div (rdvd n) hrR, inv_div]
      have hn : (n.val : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp (mem_Icc.mp (mem_filter.mp n.property).1).1)
      field_simp
    _ = (r : ℝ)⁻¹ * ∑ m ∈ Finset.univ.map inclusion, f m.val := by rw [Finset.sum_map]; rfl
    _ ≤ (r : ℝ)⁻¹ * ∑' m : Nat.factoredNumbers r.primeFactors, f m :=
      mul_le_mul_of_nonneg_left (hsNorm.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by rw [euler, hphi, mul_inv]

/-- Grouping the harmonic sum by squarefree radical gives a lower bound on the Selberg mass. -/
theorem harmonic_le_selbergMass (z : ℕ) : (harmonic z : ℝ) ≤ selbergMass z := by
  have hm (n : ℕ) (hn : n ∈ Icc 1 z) : squarefreeRadical n ∈ squarefreeUpTo z := by
    have hs := squarefree_squarefreeRadical n
    refine mem_squarefreeUpTo.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero, ?_, hs⟩
    exact (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.prod_primeFactors_dvd n)).trans (mem_Icc.mp hn).2
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  rw [← sum_fiberwise_of_maps_to hm, selbergMass]
  exact sum_le_sum fun r hr => reciprocal_radical_fiber_le z r hr

/-- An explicit upper bound with a freely chosen integer sieve level. -/
theorem primeCount_le_selbergLevel (N z : ℕ) (hz : 1 ≤ z) :
    (primeCount N : ℝ) ≤ (z + 1 : ℕ) + (N : ℝ) / Real.log (z + 1 : ℕ) + (z : ℝ)^8 := by
  have hmass : Real.log (z + 1 : ℕ) ≤ selbergMass z :=
    (log_add_one_le_harmonic z).trans (harmonic_le_selbergMass z)
  have hlog : 0 < Real.log (z + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z + 1 by omega))
  have hterm := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) N) hlog hmass
  linarith [primeCount_le_of_selbergMass N z hz]



/-- The error from the unit Selberg weights is bounded by the squared second moment. -/
theorem primeIntervalCount_le_selbergLevel_moment (m N z : ℕ) (hz : 1 ≤ z) :
    (primeIntervalCount m N : ℝ) ≤ (z + 1 - m : ℕ) + (N : ℝ) / Real.log (z + 1 : ℕ) +
      (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 := by
  have hm := primeIntervalCount_le_of_square_weights_moment m N z hz
    (invertedWeights z (selbergCoordinates z)) 1 (by positivity)
    (selbergWeight_one hz) (fun d _ => selbergWeight_abs_one hz d)
  rw [selbergQuadratic_inv_mass hz, ← div_eq_mul_inv, one_pow, one_mul] at hm
  have hlog : 0 < Real.log (z + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  have hmass : Real.log (z + 1 : ℕ) ≤ selbergMass z :=
    (log_add_one_le_harmonic z).trans (harmonic_le_selbergMass z)
  linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) N) hlog hmass]

theorem primeCount_le_selbergLevel_moment (N z : ℕ) (hz : 1 ≤ z) :
    (primeCount N : ℝ) ≤ (z + 1 : ℕ) + (N : ℝ) / Real.log (z + 1 : ℕ) +
      (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 := by
  simpa only [primeIntervalCount_zero, Nat.sub_zero] using primeIntervalCount_le_selbergLevel_moment 0 N z hz

/-- Unit-bounded weights reduce the error at sieve level z to z^6. -/
theorem primeIntervalCount_le_selbergLevel_sharp (m N z : ℕ) (hz : 1 ≤ z) :
    (primeIntervalCount m N : ℝ) ≤ (z + 1 - m : ℕ) + (N : ℝ) / Real.log (z + 1 : ℕ) + (z : ℝ)^6 := by
  have hm := primeIntervalCount_le_of_square_weights_uniform m N z hz
    (invertedWeights z (selbergCoordinates z)) 1 (by positivity)
    (selbergWeight_one hz) (fun d _ => selbergWeight_abs_one hz d)
  rw [selbergQuadratic_inv_mass hz, ← div_eq_mul_inv, one_pow, one_mul] at hm
  have hlog : 0 < Real.log (z + 1 : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  have hmass : Real.log (z + 1 : ℕ) ≤ selbergMass z :=
    (log_add_one_le_harmonic z).trans (harmonic_le_selbergMass z)
  linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) N) hlog hmass]

theorem primeCount_le_selbergLevel_sharp (N z : ℕ) (hz : 1 ≤ z) :
    (primeCount N : ℝ) ≤ (z + 1 : ℕ) + (N : ℝ) / Real.log (z + 1 : ℕ) + (z : ℝ)^6 := by
  simpa only [primeIntervalCount_zero, Nat.sub_zero] using primeIntervalCount_le_selbergLevel_sharp 0 N z hz


/-- With cutoff floor(N^t), the main coefficient is 1/t and the error is at most 3N^(6t). -/
theorem primeIntervalCount_le_of_power_cutoff (m N : ℕ) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    (primeIntervalCount m N : ℝ) ≤ (1/t) * ((N : ℝ) / Real.log N) + 3*(N : ℝ)^(6*t) := by
  let n : ℝ := N
  let x : ℝ := n^t
  let z := ⌊x⌋₊
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hx : 1 ≤ x := Real.one_le_rpow hn.le ht.le
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hz : 1 ≤ z := by apply (Nat.le_floor_iff hxp.le).mpr; simpa using hx
  have hzR : (z : ℝ) ≤ x := Nat.floor_le hxp.le
  have hzS : x < (z + 1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hlogcut : t * Real.log n ≤ Real.log (z+1 : ℕ) := by
    have h := Real.log_le_log hxp hzS.le
    change Real.log (n^t) ≤ _ at h
    simpa only [Real.log_rpow hn0, mul_comm] using h
  have hmain : n / Real.log (z+1 : ℕ) ≤ (1/t)*(n / Real.log n) := by
    calc
      _ ≤ n / (t * Real.log n) :=
        div_le_div_of_nonneg_left hn0.le (mul_pos ht hlog) hlogcut
      _ = _ := by ring
  have hpow : x^6 = n^(6*t) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num [mul_comm]
  have hx6 : x ≤ x^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (show (1 : ℕ) ≤ 6 by decide)
  have herr : ((z+1 : ℕ) : ℝ) + (z : ℝ)^6 ≤ 3*n^(6*t) := by
    rw [← hpow, Nat.cast_add, Nat.cast_one]
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) z) hzR 6
    linarith
  have hex : ((z + 1 - m : ℕ) : ℝ) ≤ (z + 1 : ℕ) := by
    exact_mod_cast Nat.sub_le (z+1) m
  linarith [primeIntervalCount_le_selbergLevel_sharp m N z hz]

theorem primeCount_le_of_power_cutoff (N : ℕ) (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) :
    (primeCount N : ℝ) ≤ (1/t) * ((N : ℝ) / Real.log N) + 3*(N : ℝ)^(6*t) := by
  simpa only [primeIntervalCount_zero] using primeIntervalCount_le_of_power_cutoff 0 N hN ht

/-- The limsup coefficient of P(N) relative to N/log N is at most six. -/
theorem primeIntervalCount_eventually_le_six_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ m : ℕ, (primeIntervalCount m N : ℝ) ≤ (6+ε) * ((N : ℝ) / Real.log N) := by
  let t : ℝ := 1/(6+ε/2)
  have ht : 0 < t := by dsimp [t]; positivity
  have hcoef : 1/t = 6+ε/2 := by simp [t]
  have hlt : 6*t < 1 := by
    dsimp [t]
    rw [mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let δ : ℝ := (1-6*t)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgrow : Filter.Tendsto (fun N : ℕ => (N : ℝ)^δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hgrow.eventually
      (Filter.eventually_ge_atTop (3 / ((ε/2)*δ) : ℝ))] with N hN hlarge
  let n : ℝ := N
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hl := Real.log_pos hn
  have hsmall : 3*n^(6*t) ≤ (ε/2)*(n/Real.log n) := by
    conv_rhs => rw [← mul_div_assoc]
    apply (le_div_iff₀ hl).mpr
    have hlog := Real.log_le_rpow_div hn0.le hδ
    have he : n^δ * n^(6*t+δ) = n := by
      rw [← Real.rpow_add hn0, show δ+(6*t+δ)=1 by dsimp [δ]; ring, Real.rpow_one]
    have hc : 3 ≤ ((ε/2)*δ) * n^δ := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (ε/2)*δ)).mp hlarge
    calc
      _ ≤ (3*n^(6*t))*(n^δ/δ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 3*n^(6*t+δ)/δ := by rw [Real.rpow_add hn0]; ring
      _ ≤ (ε/2)*n := by
        apply (div_le_iff₀ hδ).mpr
        calc
          _ ≤ (((ε/2)*δ)*n^δ)*n^(6*t+δ) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by calc
            _ = ((ε/2)*δ)*(n^δ*n^(6*t+δ)) := by ring
            _ = _ := by rw [he]; ring
  intro m
  have h := primeIntervalCount_le_of_power_cutoff m N hN ht
  rw [hcoef] at h
  change (primeIntervalCount m N : ℝ) ≤ (6+ε)*(n/Real.log n)
  linarith

theorem primeCount_eventually_le_six_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (primeCount N : ℝ) ≤ (6+ε) * ((N : ℝ) / Real.log N) := by
  filter_upwards [primeIntervalCount_eventually_le_six_add hε] with N h
  simpa only [primeIntervalCount_zero] using h 0


/-- A universal constant of 20 holds for every N≥2. -/
theorem primeCount_le_twenty_log (N : ℕ) (hN : 2 ≤ N) :
    (primeCount N : ℝ) ≤ 20 * ((N : ℝ) / Real.log N) := by
  let n : ℝ := N
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have he : 3*n^(3/4 : ℝ) ≤ 12*(n/Real.log n) := by
    conv_rhs => rw [← mul_div_assoc]
    apply (le_div_iff₀ hlog).mpr
    have h := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1/4 by norm_num)
    calc
      _ ≤ (3*n^(3/4 : ℝ))*(n^(1/4 : ℝ)/(1/4)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 12*(n^(3/4 : ℝ)*n^(1/4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  have h := primeCount_le_of_power_cutoff N hN (t := 1/8) (by norm_num)
  norm_num at h
  change (primeCount N : ℝ) ≤ 20*(n/Real.log n)
  linarith


private theorem square_sum_le {z : ℕ} (hz : 2 ≤ z) :
    (∑ d ∈ (Icc 1 z : Finset ℕ), (d : ℝ)^2) ≤ (2/3)*(z : ℝ)^3 := by
  induction z with
  | zero => omega
  | succ z ih =>
    by_cases hsmall : z < 2
    · have h : z = 1 := by omega
      subst z
      norm_num [show (Icc 1 2 : Finset ℕ) = {1,2} by decide]
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ z+1)]
      push_cast
      have hp := ih (by omega)
      have hR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 2 ≤ z by omega)
      nlinarith [sq_nonneg ((z : ℝ)-1)]

private theorem log_le_rpow_div_exp_one {x s : ℝ} (hx : 1 < x) (hs : 0 < s) :
    Real.log x ≤ x^s / (s * Real.exp 1) := by
  have hx0 := zero_lt_one.trans hx
  have hu : 0 < s*Real.log x := mul_pos hs (Real.log_pos hx)
  have he := Real.exp_le_exp.mpr (Real.log_le_sub_one_of_pos hu)
  rw [Real.exp_log hu, Real.exp_sub, mul_comm s (Real.log x),
    ← Real.rpow_def_of_pos hx0] at he
  apply (le_div_iff₀ (mul_pos hs (Real.exp_pos 1))).mpr
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (le_div_iff₀ (Real.exp_pos 1)).mp he

private theorem scaled_power_le {x c r s : ℝ} (hx : 1 < x) (hc : 0 ≤ c)
    (hs : 0 < s) (hrs : r+s = 1) :
    c*x^r ≤ (c/(s*Real.exp 1))*(x/Real.log x) := by
  have hx0 := zero_lt_one.trans hx
  conv_rhs => rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  calc
    _ ≤ c*x^r*(x^s/(s*Real.exp 1)) :=
      mul_le_mul_of_nonneg_left (log_le_rpow_div_exp_one hx hs) (by positivity)
    _ = (c/(s*Real.exp 1))*(x^r*x^s) := by ring
    _ = _ := by rw [← Real.rpow_add hx0, hrs, Real.rpow_one]

/-- For every N≥2, the squared second moment improves the uniform constant to nine. -/
theorem primeCount_le_nine_log (N : ℕ) (hN : 2 ≤ N) :
    (primeCount N : ℝ) ≤ 9 * ((N : ℝ) / Real.log N) := by
  let n : ℝ := N
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  by_cases hsmall : Real.log n ≤ 9
  · have hcard : primeCount N ≤ N := by
      unfold primeCount
      exact (card_filter_le _ _).trans (by simp)
    calc
      _ ≤ n := by
        change (primeCount N : ℝ) ≤ (N : ℝ)
        exact_mod_cast hcard
      _ ≤ 9*(n/Real.log n) := by
        conv_rhs => rw [← mul_div_assoc]
        exact (le_div_iff₀ hlog).mpr (by nlinarith)
  let x : ℝ := n^(1/7 : ℝ)
  let z := ⌊x⌋₊
  have hxpos : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hlogx : Real.log x = Real.log n / 7 := by
    dsimp [x]
    rw [Real.log_rpow hn0]
    ring
  have hx : 2 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hxpos).mp
    have hlo := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith
  have hz : 2 ≤ z := (Nat.le_floor_iff hxpos.le).mpr (by simpa using hx)
  have hzR : (z : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hzS : x < (z+1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hmain : n/Real.log (z+1 : ℕ) ≤ 7*(n/Real.log n) := by
    have hl := (Real.log_le_log hxpos hzS.le)
    rw [hlogx] at hl
    calc
      _ ≤ n/(Real.log n/7) := div_le_div_of_nonneg_left hn0.le (by positivity) hl
      _ = _ := by ring
  have hcut : ((z+1 : ℕ) : ℝ) ≤ (3/2)*x := by push_cast; linarith
  have hm : (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2) ≤ (2/3)*(z : ℝ)^3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans (square_sum_le hz)
  have hm' : (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 ≤ (4/9)*n^(6/7 : ℝ) := by
    have ht := hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg z) hzR 3)
      (by norm_num : (0 : ℝ) ≤ 2/3))
    calc
      _ ≤ ((2/3)*x^3)^2 := pow_le_pow_left₀ (by positivity) ht 2
      _ = (4/9)*x^6 := by ring
      _ = _ := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
  have he : (8/3 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hq (c s : ℝ) (hc : 0 ≤ c) (hs : 0 < s) :
      c/(s*Real.exp 1) ≤ c/(s*(8/3)) :=
    div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_left he hs.le)
  have hrat : 0 ≤ n/Real.log n := div_nonneg hn0.le hlog.le
  have h1 : (4/9)*n^(6/7 : ℝ) ≤ (7/6)*(n/Real.log n) := by
    apply (scaled_power_le hn (c := 4/9) (s := 1/7) (by norm_num) (by norm_num) (by norm_num)).trans
    have h := mul_le_mul_of_nonneg_right (hq (4/9) (1/7) (by norm_num) (by norm_num)) hrat
    norm_num at h ⊢
    exact h
  have h2 : (3/2)*x ≤ (21/32)*(n/Real.log n) := by
    dsimp [x]
    apply (scaled_power_le hn (c := 3/2) (s := 6/7) (by norm_num) (by norm_num) (by norm_num)).trans
    have h := mul_le_mul_of_nonneg_right (hq (3/2) (6/7) (by norm_num) (by norm_num)) hrat
    norm_num at h ⊢
    exact h
  have hf := primeCount_le_selbergLevel_moment N z (by omega)
  change (primeCount N : ℝ) ≤ 9*(n/Real.log n)
  linarith [hcut.trans h2, hm'.trans h1]

/-- A polynomial sieve cutoff yields an explicit logarithmic prime-count bound. -/
theorem primeCount_le_log (N : ℕ) (hN : 2 ≤ N) :
    (primeCount N : ℝ) ≤ 25 * ((N : ℝ) / Real.log N) := by
  let n : ℝ := N
  let x := n ^ (1 / 10 : ℝ)
  let z := ⌊x⌋₊
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hx : 1 ≤ x := Real.one_le_rpow hn.le (by norm_num)
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have hz : 1 ≤ z := by
    apply (Nat.le_floor_iff hxp.le).mpr
    simpa using hx
  have hzR : (z : ℝ) ≤ x := Nat.floor_le hxp.le
  have hzS : x < (z + 1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hlogN : 0 < Real.log n := Real.log_pos hn
  have hlogCut : Real.log n / 10 ≤ Real.log (z + 1 : ℕ) := by
    have h := Real.log_le_log hxp hzS.le
    change Real.log (n ^ (1 / 10 : ℝ)) ≤ _ at h
    rw [Real.log_rpow hn0] at h
    linarith
  have hmain : n / Real.log (z + 1 : ℕ) ≤ 10 * (n / Real.log n) :=
    calc
      _ ≤ n / (Real.log n / 10) :=
        div_le_div_of_nonneg_left hn0.le (by positivity) hlogCut
      _ = _ := by ring
  have hpow : x ^ (8 : ℕ) = n ^ (4 / 5 : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hone : x ≤ x ^ (8 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (show (1 : ℕ) ≤ 8 by decide)
  have hcut : (z + 1 : ℕ) + (z : ℝ)^8 ≤ 3 * n ^ (4 / 5 : ℝ) := by
    rw [← hpow, Nat.cast_add, Nat.cast_one]
    have hpowz := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) z) hzR 8
    linarith
  have herr : 3 * n ^ (4 / 5 : ℝ) ≤ 15 * (n / Real.log n) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlogN).mpr
    have hlog := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 5 by norm_num)
    have hmul : n ^ (4 / 5 : ℝ) * n ^ (1 / 5 : ℝ) = n := by
      rw [← Real.rpow_add hn0]
      norm_num
    calc
      _ ≤ (3 * n ^ (4 / 5 : ℝ)) * (n ^ (1 / 5 : ℝ) / (1 / 5)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 15 * (n ^ (4 / 5 : ℝ) * n ^ (1 / 5 : ℝ)) := by ring
      _ = _ := by rw [hmul]
  linarith [primeCount_le_selbergLevel N z hz, hcut.trans herr]

/-- Prime-valued indices of A113257 grow at most on the order of (N/log N). -/
theorem primeCount_isBigO_log :
    (fun N : ℕ => (primeCount N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ => (N : ℝ) / Real.log N) := by
  apply Asymptotics.IsBigO.of_bound 25
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with N hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (primeCount N)),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) hlog.le)] using primeCount_le_log N hN

end SelbergOptimization

section ExplicitSeven

open scoped Classical

private theorem passes_of_short_period (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ)
    (hT : ∀ p ∈ s, p*(p*(p-1)) ∣ T) (n k : ℕ) :
    passes s (n+k*T) ↔ passes s n := by
  simp only [passes, ← ZMod.natCast_eq_zero_iff]
  apply forall₂_congr
  intro p hp
  let : Fact p.Prime := ⟨hs p hp⟩
  obtain ⟨j, rfl⟩ := hT p hp
  rw [show k * (p*(p*(p-1))*j) = (k*j)*(p*(p*(p-1))) by ac_rfl, period]

private theorem short_count_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ)
    (hT : ∀ p ∈ s, p*(p*(p-1)) ∣ T) (k : ℕ) :
    sieveCount s (k*T) = k*sieveCount s T := by
  unfold sieveCount
  simp only [card_filter]
  rw [sum_blocks]
  calc
    _ = ∑ _i ∈ range k, ∑ n ∈ range T, if passes s n then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro n _
      rw [Nat.add_comm, passes_of_short_period s hs T hT]
    _ = _ := by simp

private theorem short_ratio (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ)
    (hT0 : 0 < T) (hT : ∀ p ∈ s, p*(p*(p-1)) ∣ T) :
    (sieveCount s T : ℝ) / T = ∏ p ∈ s, (1 - (1 : ℝ)/p) := by
  have e := short_count_mul s hs T hT (sievePeriod s)
  rw [Nat.mul_comm (sievePeriod s) T, sieve_count_period_mul s hs] at e
  have eR : (T : ℝ) * (sieveCount s (sievePeriod s) : ℝ) =
      (sievePeriod s : ℝ) * sieveCount s T := by exact_mod_cast e
  have hperiod : 0 < sievePeriod s := by
    apply prod_pos
    intro p hp
    have h := (hs p hp).two_le
    exact Nat.mul_pos (hs p hp).pos (Nat.mul_pos (hs p hp).pos (by omega))
  rw [← sieveRatio s hs]
  apply (div_eq_div_iff (by exact_mod_cast hT0.ne') (by exact_mod_cast hperiod.ne')).mpr
  linarith only [eR]

private theorem short_prime_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T M N : ℕ)
    (hT0 : 0 < T) (hT : ∀ p ∈ s, p*(p*(p-1)) ∣ T) (hM : ∀ p ∈ s, p < M) :
    (primeCount N : ℝ) ≤ (∏ p ∈ s, (1 - (1 : ℝ)/p)) * ((N : ℝ)+T)+M := by
  have hN : N ≤ (N/T+1)*T := by
    have ha := Nat.mod_lt N hT0
    have hb := Nat.mod_add_div N T
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N/T) T]
    omega
  have hcount : sieveCount s N ≤ (N/T+1)*sieveCount s T := by
    rw [← short_count_mul s hs T hT]
    exact card_le_card (filter_subset_filter _ (range_mono hN))
  have hP := primeCount_le s hs N M hM
  have h : (primeCount N : ℝ) ≤ ((N/T : ℕ) + (1 : ℝ)) * (sieveCount s T) + M := by
    exact_mod_cast hP.trans (Nat.add_le_add_right hcount M)
  have hpos : (0 : ℝ) < T := by exact_mod_cast hT0
  have hQ : ((N/T : ℕ) : ℝ) ≤ (N : ℝ)/T := by
    apply (le_div_iff₀ hpos).mpr
    exact_mod_cast Nat.div_mul_le_self N T
  calc
    _ ≤ ((N : ℝ)/T+1)*(sieveCount s T)+M :=
      by
        refine h.trans ?_
        gcongr
    _ = _ := by
      rw [← short_ratio s hs T hT0 hT]
      field_simp [hpos.ne']

private theorem tiny_sieve (N : ℕ) : (primeCount N : ℝ) ≤ (4/15)*(N : ℝ)+246 := by
  let s : Finset ℕ := {2,3,5}
  have info (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p*(p*(p-1)) ∣ 900 ∧ p < 6 := by
    simp [s] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have h := short_prime_bound s (fun p hp => (info p hp).1) 900 6 N (by decide)
    (fun p hp => (info p hp).2.1) (fun p hp => (info p hp).2.2)
  norm_num [s, Finset.prod_insert] at h
  linarith

private theorem small_sieve (N : ℕ) : (primeCount N : ℝ) ≤ (192/1001)*(N : ℝ)+172972814 := by
  let s : Finset ℕ := {2,3,5,7,11,13}
  have info (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p*(p*(p-1)) ∣ 901800900 ∧ p < 14 := by
    simp [s] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h := short_prime_bound s (fun p hp => (info p hp).1) 901800900 14 N (by decide)
    (fun p hp => (info p hp).2.1) (fun p hp => (info p hp).2.2)
  norm_num [s, Finset.prod_insert] at h
  linarith

private theorem exp_nat_lower (n : ℕ) : (8/3 : ℝ)^n ≤ Real.exp (n : ℝ) := by
  have h : (8/3 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8/3) h n
  simpa only [← Real.exp_nat_mul, mul_one] using hh

private theorem nat_lower_of_log_lower {n : ℝ} (hn : 0 < n) {k : ℕ}
    (h : (k : ℝ) ≤ Real.log n) : (8/3 : ℝ)^k ≤ n :=
  (exp_nat_lower k).trans (by simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr h)

private theorem small_scaled {P n r e L H K : ℝ} (hn : 0 < n) (hlog : 0 < L)
    (hP : P ≤ r*n+e) (hL : L ≤ H) (hK : K ≤ n) (hKpos : 0 < K)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hbound : H*(r+e/K) ≤ 7) :
    P ≤ 7*(n/L) := by
  conv_rhs => rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  have hdiv := div_le_div_of_nonneg_left he hKpos hK
  have hterm : (r*n+e)*L ≤ (r+e/K)*H*n := by
    calc
      _ = (r+e/n)*L*n := by field_simp [hn.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (add_le_add_right hdiv r) hL hlog.le (by positivity)) hn.le
  have e' := mul_le_mul_of_nonneg_right hbound hn.le
  nlinarith [mul_le_mul_of_nonneg_right hP hlog.le]

private theorem primeCount_le_seven_small_log (N : ℕ) (hN : 2 ≤ N) (hsmall : Real.log N ≤ 34) :
    (primeCount N : ℝ) ≤ 7*((N : ℝ)/Real.log N) := by
  let n : ℝ := N
  let L := Real.log n
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hLpos := Real.log_pos hn
  change L ≤ 34 at hsmall
  change (primeCount N : ℝ) ≤ 7*(n/L)
  by_cases hl : L ≤ 7
  · have hc : primeCount N ≤ N := (card_filter_le _ _).trans (card_range N).le
    have hc' : (primeCount N : ℝ) ≤ n := by
      change (primeCount N : ℝ) ≤ (N : ℝ)
      exact_mod_cast hc
    refine hc'.trans ?_
    conv_rhs => rw [← mul_div_assoc]
    exact (le_div_iff₀ hLpos).mpr (by nlinarith)
  by_cases h12 : L ≤ 12
  · have h900 : (900 : ℝ) ≤ n := (by norm_num : (900 : ℝ) ≤ (8/3)^7).trans
      (nat_lower_of_log_lower (k := 7) hn0 (by norm_num; exact le_of_not_ge hl))
    exact small_scaled hn0 hLpos (tiny_sieve N) h12 h900 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h24 : L ≤ 24
  · have h100000 : (100000 : ℝ) ≤ n := (by norm_num : (100000 : ℝ) ≤ (8/3)^12).trans
      (nat_lower_of_log_lower (k := 12) hn0 (by norm_num; exact le_of_not_ge h12))
    exact small_scaled hn0 hLpos (tiny_sieve N) h24 h100000 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hlarge : (16000000000 : ℝ) ≤ n :=
    (by norm_num : (16000000000 : ℝ) ≤ (8/3)^24).trans
      (nat_lower_of_log_lower (k := 24) hn0 (by norm_num; exact le_of_not_ge h24))
  exact small_scaled hn0 hLpos (small_sieve N) hsmall hlarge (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)


private theorem square_sum_half {z : ℕ} (hz : 4 ≤ z) :
    (∑ j ∈ range (z+1), (j : ℝ)^2) ≤ (z : ℝ)^3/2 := by
  induction z, hz using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ z hz ih =>
    rw [sum_range_succ]
    push_cast
    have hzR : (4 : ℝ) ≤ z := by exact_mod_cast hz
    have hstep : (z : ℝ)^3/2 + ((z : ℝ)+1)^2 ≤ ((z : ℝ)+1)^3/2 := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sub_nonneg.mpr hzR)]
    exact (add_le_add_left ih _).trans hstep

private theorem tail_log_bound {L T s : ℝ}
    (hT : 0 < T) (h : T ≤ L) (hscale : 1 ≤ s*T) :
    L ≤ (T/Real.exp (s*T))*Real.exp (s*L) := by
  have he := Real.add_one_le_exp (s*(L-T))
  have hm := mul_le_mul_of_nonneg_left he hT.le
  have hlinear : L ≤ T*(s*(L-T)+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hscale) (sub_nonneg.mpr h)]
  calc
    _ ≤ T * Real.exp (s*(L-T)) := hlinear.trans hm
    _ = _ := by
      rw [mul_sub, Real.exp_sub, div_mul_eq_mul_div, mul_comm _ T, ← mul_div_assoc]

private theorem scaled_tail {n c r s T : ℝ} (hn : 1 < n) (hc : 0 ≤ c)
    (hrs : r+s = 1) (hT : 0 < T) (h : T ≤ Real.log n) (hscale : 1 ≤ s*T) :
    c*n^r ≤ (c*T/Real.exp (s*T))*(n/Real.log n) := by
  have hn0 := zero_lt_one.trans hn
  conv_rhs => rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.log_pos hn)).mpr
  have hb : Real.log n ≤ (T/Real.exp (s*T))*n^s := by
    rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n) s]
    exact tail_log_bound hT h hscale
  calc
    _ ≤ c*n^r*((T/Real.exp (s*T))*n^s) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (c*T/Real.exp (s*T))*(n^r*n^s) := by ring
    _ = _ := by rw [← Real.rpow_add hn0, hrs, Real.rpow_one]

private theorem exp_34_tenths : (28 : ℝ) ≤ Real.exp (34/10) := by
  have h := exp_nat_lower 3
  have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2/5)
  have hm := mul_le_mul h hq (by norm_num) (by positivity)
  rw [← Real.exp_add] at hm
  norm_num at hm
  linarith

private theorem exp_34_seventeen_twentieths : (5100 : ℝ) ≤ Real.exp ((17/20)*34) := by
  have h := (by norm_num : (5100 : ℝ) ≤ (8/3)^9).trans (exp_nat_lower 9)
  exact h.trans (Real.exp_le_exp.mpr (by norm_num))

private theorem primeCount_le_seven_large_log (N : ℕ) (hN : 2 ≤ N) (hlarge : 34 ≤ Real.log N) :
    (primeCount N : ℝ) ≤ 7*((N : ℝ)/Real.log N) := by
  let n : ℝ := N
  have hn : 1 < n := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  let x := n^(3/20 : ℝ)
  let z := ⌊x⌋₊
  have hxpos : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hlogx : Real.log x = (3/20)*Real.log n := by
    dsimp [x]
    rw [Real.log_rpow hn0]
  have hx : 4 ≤ x := by
    apply (Real.log_le_log_iff (by norm_num) hxpos).mp
    have hlo := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))
    linarith
  have hz : 4 ≤ z := (Nat.le_floor_iff hxpos.le).mpr (by simpa using hx)
  have hzR : (z : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hzS : x < (z+1 : ℕ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
  have hmain : n/Real.log (z+1 : ℕ) ≤ (20/3)*(n/Real.log n) := by
    have hl := (Real.log_le_log hxpos hzS.le)
    rw [hlogx] at hl
    calc
      _ ≤ n/((3/20)*Real.log n) := div_le_div_of_nonneg_left hn0.le (by positivity) hl
      _ = _ := by ring
  have hcut : ((z+1 : ℕ) : ℝ) ≤ (3/2)*x := by push_cast; linarith
  have hsub : squarefreeUpTo z ⊆ range (z+1) := by
    intro d hd
    rw [mem_range]
    exact Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hd).1).2
  have hm : (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2) ≤ (z : ℝ)^3/2 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (square_sum_half hz)
  have hm' : (∑ d ∈ squarefreeUpTo z, (d : ℝ)^2)^2 ≤ (1/4)*n^(9/10 : ℝ) := by
    have ht := hm.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg z) hzR 3)
      (by norm_num : (0 : ℝ) ≤ 2))
    calc
      _ ≤ (x^3/2)^2 := pow_le_pow_left₀ (by positivity) ht 2
      _ = (1/4)*x^6 := by ring
      _ = _ := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
  have hrat : 0 ≤ n/Real.log n := div_nonneg hn0.le hlog.le
  have h1 : (1/4)*n^(9/10 : ℝ) ≤ (17/56)*(n/Real.log n) := by
    apply (scaled_tail hn (c := 1/4) (s := 1/10) (by norm_num)
      (by norm_num) (by norm_num) hlarge (by norm_num)).trans
    have he : (28 : ℝ) ≤ Real.exp ((1/10)*34) := by
      rw [show (1/10 : ℝ)*34 = 34/10 by norm_num]
      exact exp_34_tenths
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (1/4)*34) (by norm_num) he
    apply mul_le_mul_of_nonneg_right _ hrat
    norm_num at h ⊢
    exact h
  have h2 : (3/2)*x ≤ (1/100)*(n/Real.log n) := by
    dsimp [x]
    apply (scaled_tail hn (c := 3/2) (s := 17/20) (by norm_num)
      (by norm_num) (by norm_num) hlarge (by norm_num)).trans
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (3/2)*34)
      (by norm_num) exp_34_seventeen_twentieths
    apply mul_le_mul_of_nonneg_right _ hrat
    norm_num at h ⊢
    exact h
  have hf := primeCount_le_selbergLevel_moment N z (by omega)
  change (primeCount N : ℝ) ≤ 7*(n/Real.log n)
  linarith [hcut.trans h2, hm'.trans h1]

/-- Every initial interval has at most $7N/\log N$ prime-valued indices. -/
theorem primeCount_le_seven_log (N : ℕ) (hN : 2 ≤ N) :
    (primeCount N : ℝ) ≤ 7*((N : ℝ)/Real.log N) := by
  by_cases h : Real.log N ≤ 34
  · exact primeCount_le_seven_small_log N hN h
  · exact primeCount_le_seven_large_log N hN (le_of_not_ge h)

end ExplicitSeven

section PrimePowerShift

private def ppStep (p r : ℕ) : ℕ := p^r*(p-1)

private def ppTail (p r n : ℕ) : ℕ :=
  ∑ j ∈ range (ppStep p r), (ppStep p r-j)^(2*(n+j+1)^2)

private theorem refl_sum (n : ℕ) :
    a n = ∑ j ∈ range n, (n-j)^(2*(j+1)^2) := by
  unfold a
  refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    rw [mem_Icc] at hi hj
    omega
  · intro j hj
    rw [mem_range] at hj
    exact ⟨n-j, mem_Icc.mpr (by omega), by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [← pow_mul, show n-(n-i) = i by omega]

private theorem shift_tail_mod (m n L : ℕ) (hdiv : m ∣ L) :
    (a (n+L) : ZMod m) = (a n : ZMod m) +
      ((∑ j ∈ range L, (L-j)^(2*(n+j+1)^2) : ℕ) : ZMod m) := by
  have hL : (L : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  rw [refl_sum (n+L), sum_range_add, refl_sum n]
  push_cast
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show n+L-j = (n-j)+L by omega, Nat.cast_add, hL, add_zero]
  · apply sum_congr rfl
    intro j _
    rw [Nat.add_sub_add_left]

private theorem pp_shift_tail (p r n : ℕ) :
    (a (n+ppStep p r) : ZMod (p^r)) =
      (a n : ZMod (p^r))+(ppTail p r n : ZMod (p^r)) :=
  shift_tail_mod (p^r) n (ppStep p r) (dvd_mul_right _ _)

private theorem pow_add_square_zero {R : Type*} [CommRing R] (a b : R) (hb : b^2 = 0)
    (e : ℕ) : (a+b)^(e+1) = a^(e+1)+((e: R)+1)*a^e*b := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ (a+b), ih, Nat.cast_succ, pow_succ a (e+1), pow_succ a e]
    linear_combination ((e : R)+1)*a^e*hb


private theorem prime_power_exp_congr {p k b e f : ℕ} (hp : p.Prime)
    (he : k+1 ≤ e) (hf : k+1 ≤ f) (h : e ≡ f [MOD ppStep p k]) :
    (b : ZMod (p^(k+1)))^e = (b : ZMod (p^(k+1)))^f := by
  by_cases hdiv : p ∣ b
  · have hz (j : ℕ) (hj : k+1 ≤ j) : (b : ZMod (p^(k+1)))^j = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd_of_le hdiv hj
    rw [hz _ he, hz _ hf]
  · have hunit : Nat.Coprime b (p^(k+1)) :=
      ((hp.coprime_iff_not_dvd.mpr hdiv).symm).pow_right _
    have heuler := Nat.ModEq.pow_totient hunit
    rw [Nat.totient_prime_pow_succ hp] at heuler
    have hbase : (b : ZMod (p^(k+1)))^(ppStep p k) = 1 := by
      simpa [ppStep, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
    have hred (j : ℕ) : (b : ZMod (p^(k+1)))^j =
        (b : ZMod (p^(k+1)))^(j % ppStep p k) := by
      conv_lhs =>
        rw [← Nat.mod_add_div j (ppStep p k), pow_add, pow_mul, hbase, one_pow, mul_one]
    rw [hred e, hred f, h]

private theorem even_group_sum {R : Type*} [CommRing R] (p s : ℕ) (c q : R)
    (hs : 0 < s) (hquad : q^2 = 0) (hpq : (p : R)*q = 0) :
    (∑ t ∈ range p, (c-(t : R)*q)^(2*s)) = (p : R)*c^(2*s) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let e := 2*j+1
  have he : 2*(j+1) = e+1 := by dsimp [e]; omega
  have hterm (t : ℕ) : (c-(t : R)*q)^(2*(j+1)) =
      c^(2*(j+1))-((2*(j+1) : ℕ) : R)*c^e*q*(t : R) := by
    have hb : (-((t : R)*q))^2 = 0 := by
      rw [neg_sq, mul_pow, hquad, mul_zero]
    have h := pow_add_square_zero c (-((t : R)*q)) hb e
    rw [← he] at h
    rw [sub_eq_add_neg, h]
    have hcast : (e : R)+1 = ((2*(j+1) : ℕ) : R) := by
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : R)) he.symm
    rw [hcast]
    ring
  simp_rw [hterm]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hsum : (∑ t ∈ range p, (t : R))*2 = (p : R)*((p-1 : ℕ) : R) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : R)) (sum_range_id_mul_two p)
  have hvanish : ((2*(j+1) : ℕ) : R)*c^e*q*(∑ t ∈ range p, (t : R)) = 0 := by
    calc
      _ = ((j+1 : ℕ) : R)*c^e*q*((∑ t ∈ range p, (t : R))*2) := by
        push_cast
        ring
      _ = ((j+1 : ℕ) : R)*c^e*((p-1 : ℕ) : R)*((p : R)*q) := by rw [hsum]; ring
      _ = 0 := by rw [hpq, mul_zero]
  rw [hvanish, sub_zero]


private theorem ppTail_reduce {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    ppTail p (k+1) n ≡ p*ppTail p k n [MOD p^(k+1)] := by
  let q := ppStep p k
  let L := ppStep p (k+1)
  have hL : L = p*q := by dsimp [L, q, ppStep]; rw [pow_succ']; ac_rfl
  have hpq : (p : ZMod (p^(k+1)))*(q : ZMod (p^(k+1))) = 0 := by
    rw [← Nat.cast_mul, ← hL]
    change (L : ZMod (p^(k+1))) = 0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
  have hquad : (q : ZMod (p^(k+1)))^2 = 0 := by
    rw [← Nat.cast_pow]
    change ((q^2 : ℕ) : ZMod (p^(k+1))) = 0
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    change p^(k+1) ∣ (p^k*(p-1))^2
    rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow _ (by omega : k+1 ≤ k*2)).trans (dvd_mul_right _ _)
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold ppTail
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  change (∑ j ∈ range L, ((L-j : ℕ) : ZMod (p^(k+1)))^(2*(n+j+1)^2)) =
    (p : ZMod (p^(k+1)))*(∑ u ∈ range q, ((q-u : ℕ) : ZMod (p^(k+1)))^(2*(n+u+1)^2))
  rw [hL, sum_blocks, sum_comm, mul_sum]
  apply sum_congr rfl
  intro u hu
  have hu' := mem_range.mp hu
  let s := (n+u+1)^2
  have hs : 0 < s := by dsimp [s]; positivity
  have term (t : ℕ) (ht : t ∈ range p) :
      (((p*q-(t*q+u) : ℕ) : ZMod (p^(k+1)))^(2*(n+(t*q+u)+1)^2)) =
      (((L-u : ℕ) : ZMod (p^(k+1)))-(t : ZMod (p^(k+1)))*(q : ZMod (p^(k+1))))^(2*s) := by
    have ht' := mem_range.mp ht
    have htu : t*q+u ≤ p*q := by
      have hmul := Nat.mul_le_mul_right q (show t+1 ≤ p by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hL' : u ≤ L := by rw [hL]; omega
    have hm0 : t*q ≡ 0 [MOD q] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have heq : n+(t*q+u)+1 ≡ n+u+1 [MOD q] := by
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.add_zero] using
        hm0.add (Nat.ModEq.refl (n+u+1))
    have hcong := (Nat.ModEq.refl 2).mul (heq.pow 2)
    have hpow₁ : k+1 ≤ 2*(n+(t*q+u)+1)^2 := by
      have he := Nat.le_self_pow (by decide : 2 ≠ 0) (n+(t*q+u)+1)
      omega
    have hpow₂ : k+1 ≤ 2*s := by
      have he := Nat.le_self_pow (by decide : 2 ≠ 0) (n+u+1)
      dsimp [s]
      omega
    change (2*(n+(t*q+u)+1)^2) ≡ 2*s [MOD ppStep p k] at hcong
    rw [prime_power_exp_congr hp hpow₁ hpow₂ hcong]
    rw [Nat.cast_sub htu, Nat.cast_sub hL', Nat.cast_add, hL]
    simp only [Nat.cast_mul]
    ring
  have hgroup := (sum_congr rfl term).trans (even_group_sum p s _ _ hs hquad hpq)
  apply hgroup.trans
  have hbase : (L-u : ℕ) ≡ q-u [MOD p^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hq0 : (q : ZMod (p^k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
    have hL0 : (L : ZMod (p^k)) = 0 := by rw [hL, Nat.cast_mul, hq0, mul_zero]
    have huL : u ≤ L := by
      rw [hL]
      exact hu'.le.trans (by simpa using Nat.mul_le_mul_right q (show 1 ≤ p by have := hp.two_le; omega))
    rw [Nat.cast_sub huL, Nat.cast_sub hu'.le, hq0, hL0]
  have hcast := (hbase.pow (2*s)).mul_left' p
  rw [← pow_succ'] at hcast
  simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcast


private theorem ppTail_mod {p : ℕ} [Fact p.Prime] (r n : ℕ) (hn : r+1 ≤ n) :
    ppTail p (r+1) n + p^r*goodExponents p ≡ 0 [MOD p^(r+1)] := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul, Nat.zero_add, pow_one, ← ZMod.natCast_eq_natCast_iff,
      Nat.cast_add, Nat.cast_zero]
    have h : (a (n+p*(p-1)) : ZMod p) =
        (a n : ZMod p)+(ppTail p 1 n : ZMod p) := by
      unfold ppTail ppStep
      rw [pow_one]
      exact shift_tail_mod p n (p*(p-1)) (dvd_mul_right _ _)
    have hs := shift p n
    linear_combination hs - h
  | succ r ih =>
    have hred := ppTail_reduce (p := p) (k := r+1) (n := n) Fact.out (by omega) hn
    have hlower := (ih (by omega)).mul_left' p
    have hlower' :
        p*(ppTail p (r+1) n + p^r*goodExponents p) ≡ 0 [MOD p^(r+1+1)] := by
      simpa only [← pow_succ', Nat.mul_zero] using hlower
    calc
      _ ≡ p*ppTail p (r+1) n + p^(r+1)*goodExponents p [MOD p^(r+1+1)] :=
        hred.add_right _
      _ ≡ p*(ppTail p (r+1) n + p^r*goodExponents p) [MOD p^(r+1+1)] := by
        rw [Nat.mul_add, pow_succ' p r, Nat.mul_assoc]
      _ ≡ 0 [MOD p^(r+1+1)] := hlower'

/-- At modulus $p^{r+1}$ a block of length $p^{r+1}(p-1)$ changes the
sequence by $-p^r C_p$ once the index is at least $r+1$. -/
theorem prime_power_shift (p : ℕ) [Fact p.Prime] (r n : ℕ) (hn : r+1 ≤ n) :
    (a (n+p^(r+1)*(p-1)) : ZMod (p^(r+1))) =
      (a n : ZMod (p^(r+1))) - (p : ZMod (p^(r+1)))^r*(goodExponents p : ZMod (p^(r+1))) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ppTail_mod (p := p) r n hn)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero] at h
  change (a (n+ppStep p (r+1)) : ZMod (p^(r+1))) = _
  rw [pp_shift_tail]
  linear_combination h


/-- Iterating the prime-power shift multiplies the change by the number of steps. -/
theorem prime_power_shift_mul (p : ℕ) [Fact p.Prime] (r n t : ℕ) (hn : r+1 ≤ n) :
    (a (n+t*(p^(r+1)*(p-1))) : ZMod (p^(r+1))) =
      (a n : ZMod (p^(r+1))) -
        (t : ZMod (p^(r+1)))*(p : ZMod (p^(r+1)))^r*(goodExponents p : ZMod (p^(r+1))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let L := p^(r+1)*(p-1)
    have hh := prime_power_shift p r (n+t*L) (by omega)
    change (a ((n+t*L)+L) : ZMod (p^(r+1))) = _ at hh
    change (a (n+(t+1)*L) : ZMod (p^(r+1))) = _
    rw [Nat.succ_mul, ← Nat.add_assoc, hh, ih, Nat.cast_succ]
    ring

/-- The residues modulo $p^{r+1}$ repeat after $p$ prime-power shift steps. -/
theorem prime_power_period (p : ℕ) [Fact p.Prime] (r n t : ℕ) (hn : r+1 ≤ n) :
    (a (n+t*(p^(r+2)*(p-1))) : ZMod (p^(r+1))) =
      (a n : ZMod (p^(r+1))) := by
  rw [show t*(p^(r+2)*(p-1)) = (t*p)*(p^(r+1)*(p-1)) by rw [pow_succ']; ring,
    prime_power_shift_mul p r n (t*p) hn, Nat.cast_mul]
  have hz : (p : ZMod (p^(r+1)))^(r+1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [mul_assoc (t : ZMod (p^(r+1))), ← pow_succ', hz, mul_zero, zero_mul, sub_zero]


private theorem phase_rank_one {p n b j k : ℕ} [Fact p.Prime] (hb : ¬p ∣ b)
    (he : (a (n+j*(b*(p*(p-1)))) : ZMod p) = (a (n+k*(b*(p*(p-1)))) : ZMod p)) :
    j ≡ k [MOD p] := by
  have hb' : (b : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hc := goodExponents_ne_zero p
  rw [← Nat.mul_assoc j b, ← Nat.mul_assoc k b, shift_mul, shift_mul] at he
  simp only [Nat.cast_mul, mul_assoc] at he
  have he' := sub_right_inj.mp he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_right_cancel₀ (mul_ne_zero hb' hc) he')

/-- Equal output residues force the two phase numbers to agree modulo the
same prime power. The phase step can have any multiplier coprime to the prime. -/
theorem prime_power_phase_modEq {p : ℕ} [Fact p.Prime] (r n b : ℕ) (hn : r+1 ≤ n)
    (hb : ¬p ∣ b) (j k : ℕ)
    (he : (a (n+j*(b*(p*(p-1)))) : ZMod (p^(r+1))) =
          (a (n+k*(b*(p*(p-1)))) : ZMod (p^(r+1)))) :
    j ≡ k [MOD p^(r+1)] := by
  induction r with
  | zero =>
    have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    rw [Nat.zero_add, pow_one] at he' ⊢
    exact phase_rank_one hb ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he')
  | succ r ih =>
    let step := b*(p*(p-1))
    have helower : (a (n+j*step) : ZMod (p^(r+1))) = (a (n+k*step) : ZMod (p^(r+1))) := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).of_dvd (pow_dvd_pow _ (by omega))
    have hlow := ih (by omega) helower
    have ordered (lo hi : ℕ) (hle : lo ≤ hi) (hm : lo ≡ hi [MOD p^(r+1)])
        (hf : (a (n+lo*step) : ZMod (p^(r+1+1))) = (a (n+hi*step) : ZMod (p^(r+1+1)))) :
        lo ≡ hi [MOD p^(r+1+1)] := by
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hm
      have hihi : hi = lo+p^(r+1)*t := by omega
      have hpoint : n+hi*step = (n+lo*step)+(t*b)*(p^(r+1+1)*(p-1)) := by
        rw [hihi, pow_succ' p (r+1)]
        dsimp [step]
        ring
      have hh := prime_power_shift_mul p (r+1) (n+lo*step) (t*b) (by omega)
      rw [hpoint, hh] at hf
      have hz : (((t*b : ℕ) : ZMod (p^(r+1+1))))*
          (p : ZMod (p^(r+1+1)))^(r+1)*(goodExponents p : ZMod (p^(r+1+1))) = 0 := by
        linear_combination hf
      have hdiv : p^(r+1+1) ∣ p^(r+1)*(t*b*goodExponents p) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_mul, Nat.cast_pow] at hz ⊢
        linear_combination hz
      have hp : p.Prime := Fact.out
      have hdiv' : p ∣ t*b*goodExponents p := by
        rw [pow_succ p (r+1)] at hdiv
        exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdiv
      have hc : ¬p ∣ goodExponents p := by
        rw [← ZMod.natCast_eq_zero_iff]
        exact goodExponents_ne_zero p
      have ht' : p ∣ t :=
        (hp.dvd_mul.mp ((hp.dvd_mul.mp hdiv').resolve_right hc)).resolve_right hb
      apply (Nat.modEq_iff_dvd' hle).mpr
      rw [ht, pow_succ p (r+1)]
      exact Nat.mul_dvd_mul_left _ ht'
    rcases le_total j k with hjk | hkj
    · exact ordered j k hjk hlow he
    · exact (ordered k j hkj hlow.symm he.symm).symm

/-- A prime-power phase sweep attains each residue exactly once. -/
theorem unique_prime_power_phase {p : ℕ} [Fact p.Prime] (r n b : ℕ) (hn : r+1 ≤ n)
    (hb : ¬p ∣ b) (v : ZMod (p^(r+1))) :
    ∃! j : Fin (p^(r+1)), (a (n+j.val*(b*(p*(p-1)))) : ZMod (p^(r+1))) = v := by
  have hp : p.Prime := Fact.out
  let : NeZero (p^(r+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f (j : Fin (p^(r+1))) : ZMod (p^(r+1)) := a (n+j.val*(b*(p*(p-1))))
  have inj : Function.Injective f := by
    intro j k h
    apply Fin.ext
    have hm := prime_power_phase_modEq r n b hn hb j.val k.val h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt] using hm
  let e := ZMod.finEquiv (p^(r+1))
  have surj := Finite.surjective_of_injective (e.symm.injective.comp inj)
  obtain ⟨j, hj⟩ := surj (e.symm v)
  have hj' : f j = v := e.symm.injective hj
  exact ⟨j, hj', fun k hk => inj (hk.trans hj'.symm)⟩

end PrimePowerShift

section PrimePowerPatterns

open scoped Classical

/-- A shared period of simultaneous prime-power conditions. The condition
at p uses modulus p^(order p + 1). -/
def powerPeriod (s : Finset ℕ) (order : ℕ → ℕ) : ℕ :=
  ∏ p ∈ s, p^(order p+2)*(p-1)

/-- Each modulus has its own prescribed residue and shift of the index. -/
def powerMatches (s : Finset ℕ) (order offset target : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ s, (a (n+offset p) : ZMod (p^(order p+1))) = target p

/-- Count matching starts in the half-open interval from n to n+length. -/
noncomputable def powerCount (s : Finset ℕ) (order offset target : ℕ → ℕ)
    (n length : ℕ) : ℕ :=
  ((range length).filter (fun j => powerMatches s order offset target (n+j))).card

private theorem powerMatches_periodic (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (order offset target : ℕ → ℕ) (n d : ℕ) (hn : ∀ p ∈ s, order p+1 ≤ n)
    (hd : powerPeriod s order ∣ d) :
    powerMatches s order offset target (n+d) ↔ powerMatches s order offset target n := by
  unfold powerMatches
  apply forall₂_congr
  intro p hp
  let : Fact p.Prime := ⟨hs p hp⟩
  obtain ⟨j, rfl⟩ := (dvd_prod_of_mem (fun q : ℕ => q^(order q+2)*(q-1)) hp).trans hd
  have he : n+(p^(order p+2)*(p-1))*j+offset p =
      (n+offset p)+j*(p^(order p+2)*(p-1)) := by ac_rfl
  rw [he, prime_power_period p (order p) (n+offset p) j (by have h := hn p hp; omega)]

private theorem powerCount_mul (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (order offset target : ℕ → ℕ) (n k : ℕ) (hn : ∀ p ∈ s, order p+1 ≤ n) :
    powerCount s order offset target n (k*powerPeriod s order) =
      k*powerCount s order offset target n (powerPeriod s order) := by
  unfold powerCount
  simp only [card_filter]
  rw [sum_blocks]
  calc
    _ = ∑ _i ∈ range k, ∑ j ∈ range (powerPeriod s order),
          if powerMatches s order offset target (n+j) then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show n+(i*powerPeriod s order+j) = (n+j)+i*powerPeriod s order by ac_rfl,
        powerMatches_periodic s hs order offset target (n+j) _
          (fun p hp => (hn p hp).trans (Nat.le_add_right _ _)) (dvd_mul_left _ _)]
    _ = _ := by simp

private theorem count_power_phases {p : ℕ} [Fact p.Prime] (r n b : ℕ)
    (hn : r+1 ≤ n) (hb : ¬ p ∣ b) (v : ZMod (p^(r+1))) :
    (∑ j ∈ range (p^(r+1)), if
      (a (n+j*(b*(p*(p-1)))) : ZMod (p^(r+1))) = v then (1 : ℕ) else 0) = 1 := by
  let hit (j : ℕ) := (a (n+j*(b*(p*(p-1)))) : ZMod (p^(r+1))) = v
  obtain ⟨j, hj, hu⟩ := unique_prime_power_phase r n b hn hb v
  have HH : (range (p^(r+1))).filter hit = {j.val} := by
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    exact ⟨fun ⟨hi, hv⟩ => congrArg Fin.val (hu ⟨i, hi⟩ hv),
      fun h => h ▸ ⟨j.isLt, hj⟩⟩
  change (∑ j ∈ range (p^(r+1)), if hit j then 1 else 0) = 1
  rw [← card_filter, HH, card_singleton]

/-- Every tuple of prime-power residues occurs the same number of times in a
full product period. Each prime power can be checked at its own offset. -/
theorem power_count (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (order offset target : ℕ → ℕ) (n : ℕ) (hn : ∀ p ∈ s, order p+1 ≤ n) :
    powerCount s order offset target n (powerPeriod s order) =
      ∏ p ∈ s, p*(p-1) := by
  induction s using Finset.induction_on_max with
  | empty =>
    simp [powerCount, powerPeriod, powerMatches]
  | insert p s hl ih =>
    have hpn : p ∉ s := fun hp => (Nat.lt_irrefl p) (hl p hp)
    have hp : p.Prime := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) : q.Prime := hs q (mem_insert_of_mem hq)
    have hn' (q : ℕ) (hq : q ∈ s) : order q+1 ≤ n := hn q (mem_insert_of_mem hq)
    have hnp := hn p (mem_insert_self ..)
    let : Fact p.Prime := ⟨hp⟩
    let P := powerPeriod s order
    let r := order p
    let L := p*(p-1)
    let D := P*L
    have hP : ¬p ∣ P := by
      intro hd
      obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
      have hql := hl q hq
      have hqpos := (hs' q hq).pos
      have hq2 := (hs' q hq).two_le
      rcases hp.dvd_mul.mp hdq with h | h
      · exact (Nat.not_dvd_of_pos_of_lt hqpos hql) (hp.dvd_of_dvd_pow h)
      · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : q-1 < p)) h
    have hD : P ∣ D := dvd_mul_right _ _
    have hperiod : powerPeriod (insert p s) order = p^(r+1)*D := by
      rw [powerPeriod, prod_insert hpn]
      change (p^(r+2)*(p-1))*P = p^(r+1)*(P*(p*(p-1)))
      rw [pow_succ p (r+1)]
      ac_rfl
    have hcount : powerCount (insert p s) order offset target n (p^(r+1)*D) =
        powerCount s order offset target n D := by
      unfold powerCount
      rw [card_filter, sum_blocks, sum_comm, card_filter]
      apply sum_congr rfl
      intro j hj
      have hhit (i : ℕ) : powerMatches (insert p s) order offset target (n+(i*D+j)) ↔
          (a ((n+j+offset p)+i*D) : ZMod (p^(r+1))) = target p ∧
            powerMatches s order offset target (n+j) := by
        simp only [powerMatches, forall_mem_insert]
        rw [show n+(i*D+j)+offset p = (n+j+offset p)+i*D by ac_rfl]
        apply and_congr_right
        intro _
        change powerMatches s order offset target (n+(i*D+j)) ↔ powerMatches s order offset target (n+j)
        rw [show n+(i*D+j) = (n+j)+i*D by ac_rfl]
        exact powerMatches_periodic s hs' order offset target (n+j) _
          (fun q hq => (hn' q hq).trans (Nat.le_add_right _ _)) (hD.trans (dvd_mul_left _ _))
      simp only [hhit]
      by_cases h : powerMatches s order offset target (n+j)
      · simp only [h, and_true, if_true]
        exact count_power_phases r (n+j+offset p) P (by dsimp [r]; omega) hP (target p)
      · simp [h]
    rw [hperiod, hcount, show D = L*P by exact Nat.mul_comm ..,
      powerCount_mul s hs' order offset target n L hn', ih hs' hn', prod_insert hpn]


private theorem modEq_prime_tuple (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (order : ℕ → ℕ) (x y : ℕ) :
    x ≡ y [MOD ∏ p ∈ s, p^(order p+1)] ↔ ∀ p ∈ s, x ≡ y [MOD p^(order p+1)] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert p s hpn ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hco : Nat.Coprime (p^(order p+1)) (∏ q ∈ s, q^(order q+1)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hn : p ≠ q := fun he => hpn (he ▸ hq)
      exact (((Nat.coprime_primes hp (hs' q hq)).mpr hn).pow_left _).pow_right _
    rw [prod_insert hpn, ← Nat.modEq_and_modEq_iff_modEq_mul hco, ih hs', forall_mem_insert]

/-- A period for the ordinary residues modulo d after all prime-power
conditions have reached their stable range. -/
def modulusPeriod (d : ℕ) : ℕ :=
  powerPeriod d.primeFactors (fun p => d.factorization p-1)

private theorem order_add_one_of_mem {d p : ℕ} (hd : d ≠ 0) (hp : p ∈ d.primeFactors) :
    d.factorization p-1+1 = d.factorization p := by
  have hh := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd
    (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Each residue of every positive modulus has the same count over a complete
period once the starting index is at least every prime-power exponent. -/
theorem modulus_count (d v n : ℕ) (hd : d ≠ 0)
    (hn : ∀ p ∈ d.primeFactors, d.factorization p ≤ n) :
    ((range (modulusPeriod d)).filter (fun j => a (n+j) ≡ v [MOD d])).card =
      ∏ p ∈ d.primeFactors, p*(p-1) := by
  let order (p : ℕ) := d.factorization p-1
  have hs (p : ℕ) (hp : p ∈ d.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have hs' (p : ℕ) (hp : p ∈ d.primeFactors) : order p+1 ≤ n := by
    simpa only [order, order_add_one_of_mem hd hp] using hn p hp
  have hprod : (∏ p ∈ d.primeFactors, p^(order p+1)) = d := by
    calc
      _ = ∏ p ∈ d.primeFactors, p^d.factorization p := by
        apply prod_congr rfl
        intro p hp
        rw [show order p+1 = d.factorization p from order_add_one_of_mem hd hp]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd).symm
  have he (j : ℕ) : powerMatches d.primeFactors order (fun _ => 0) (fun _ => v) (n+j) ↔
      a (n+j) ≡ v [MOD d] := by
    have hh := modEq_prime_tuple d.primeFactors hs order (a (n+j)) v
    rw [hprod] at hh
    simpa only [powerMatches, Nat.add_zero, ZMod.natCast_eq_natCast_iff] using hh.symm
  simpa only [powerCount, modulusPeriod, he, order] using
    power_count d.primeFactors hs order (fun _ => 0) (fun _ => v) n hs'

/-- The period length is the modulus times the common count of any residue. -/
theorem modulusPeriod_eq (d : ℕ) (hd : d ≠ 0) :
    modulusPeriod d = d*(∏ p ∈ d.primeFactors, p*(p-1)) := by
  calc
    modulusPeriod d =
        (∏ p ∈ d.primeFactors, p^d.factorization p)*(∏ p ∈ d.primeFactors, p*(p-1)) := by
      unfold modulusPeriod powerPeriod
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have e := order_add_one_of_mem hd hp
      rw [show d.factorization p-1+2 = d.factorization p+1 by omega, pow_succ, Nat.mul_assoc]
    _ = _ := congrArg (fun t : ℕ => t*(∏ p ∈ d.primeFactors, p*(p-1)))
      (Nat.prod_primeFactors_pow_factorization hd).symm

end PrimePowerPatterns

section PrimePowerRemainder

open scoped Classical

/-- Count indices of a given residue in an interval starting at n. -/
noncomputable def modulusIntervalCount (d v n length : ℕ) : ℕ :=
  ((range length).filter (fun j => a (n+j) ≡ v [MOD d])).card

private theorem modulusIntervalCount_mono (d v n : ℕ) :
    Monotone (modulusIntervalCount d v n) := by
  intro a b hab
  exact card_le_card (filter_subset_filter _ (range_mono hab))

private theorem modulusIntervalCount_add (d v n a b : ℕ) :
    modulusIntervalCount d v n (a+b) =
      modulusIntervalCount d v n a + modulusIntervalCount d v (n+a) b := by
  simp only [modulusIntervalCount, card_filter, sum_range_add, Nat.add_assoc]

private theorem modulusIntervalCount_multiple (d v n k : ℕ) (hd : d ≠ 0)
    (hn : ∀ p ∈ d.primeFactors, d.factorization p ≤ n) :
    modulusIntervalCount d v n (k*modulusPeriod d) =
      k*(∏ p ∈ d.primeFactors, p*(p-1)) := by
  induction k with
  | zero => simp [modulusIntervalCount]
  | succ k ih =>
    rw [Nat.succ_mul, modulusIntervalCount_add, ih]
    have hnp (p : ℕ) (hp : p ∈ d.primeFactors) :
        d.factorization p ≤ n+k*modulusPeriod d := (hn p hp).trans (Nat.le_add_right _ _)
    have h := modulus_count d v (n+k*modulusPeriod d) hd hnp
    change modulusIntervalCount d v (n+k*modulusPeriod d) (modulusPeriod d) = _ at h
    rw [h, Nat.succ_mul]

private theorem modulusIntervalCount_error (d v n N : ℕ) (hd : d ≠ 0)
    (hn : ∀ p ∈ d.primeFactors, d.factorization p ≤ n) :
    |(modulusIntervalCount d v n N : ℝ) - (N : ℝ)/d| ≤
      ((∏ p ∈ d.primeFactors, p*(p-1) : ℕ) : ℝ) := by
  let T := modulusPeriod d
  let D := ∏ p ∈ d.primeFactors, p*(p-1)
  have hD0 : 0 < D := by
    apply prod_pos
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact Nat.mul_pos h.pos (Nat.sub_pos_of_lt h.one_lt)
  have hT : T = d*D := modulusPeriod_eq d hd
  have hT0 : 0 < T := hT ▸ Nat.mul_pos (Nat.pos_of_ne_zero hd) hD0
  let q := N / T
  have lower : q*T ≤ N := Nat.div_mul_le_self N T
  have upper : N ≤ (q+1)*T := by
    have h1 := Nat.mod_lt N hT0
    have h2 := Nat.mod_add_div N T
    dsimp [q]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N/T) T]
    omega
  have brackets (k : ℕ) : modulusIntervalCount d v n (k*T) = k*D :=
    modulusIntervalCount_multiple d v n k hd hn
  have hlo := modulusIntervalCount_mono d v n lower
  have hhi := modulusIntervalCount_mono d v n upper
  rw [brackets] at hlo hhi
  have hdR : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hTR : (T : ℝ) = (d : ℝ)*(D : ℝ) := by exact_mod_cast hT
  have hLowExp : (q : ℝ)*D ≤ (N : ℝ)/d := by
    apply (le_div_iff₀ hdR).mpr
    rw [mul_assoc, mul_comm (D : ℝ), ← hTR]
    exact_mod_cast lower
  have hHighExp : (N : ℝ)/d ≤ ((q : ℝ)+1)*D := by
    apply (div_le_iff₀ hdR).mpr
    rw [mul_assoc, mul_comm (D : ℝ), ← hTR]
    exact_mod_cast upper
  have hLowActual : (q : ℝ)*D ≤ modulusIntervalCount d v n N := by exact_mod_cast hlo
  have hHighActual : (modulusIntervalCount d v n N : ℝ) ≤ ((q : ℝ)+1)*D := by exact_mod_cast hhi
  change |(modulusIntervalCount d v n N : ℝ) - (N : ℝ)/d| ≤ (D : ℝ)
  exact abs_le.mpr ⟨by linarith only [hLowActual,hHighExp], by linarith only [hHighActual,hLowExp]⟩

/-- The initial discrepancy is at most the largest prime exponent plus
the square of the product of the distinct primes of d. -/
theorem modulus_count_remainder (d v N : ℕ) (hd : d ≠ 0) :
    |(modulusIntervalCount d v 0 N : ℝ) - (N : ℝ)/d| ≤
      ((d.primeFactors.sup fun p => d.factorization p : ℕ) : ℝ) +
        ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ)^2 := by
  let M := d.primeFactors.sup fun p => d.factorization p
  let D := ∏ p ∈ d.primeFactors, p*(p-1)
  let P := ∏ p ∈ d.primeFactors, p
  have hD : D ≤ P^2 := by
    unfold D P
    rw [← Finset.prod_pow]
    exact prod_le_prod' fun p _ =>
      (Nat.mul_le_mul_left p (Nat.sub_le p 1)).trans_eq (pow_two p).symm
  have hDR : (D : ℝ) ≤ (P : ℝ)^2 := by exact_mod_cast hD
  have prefix_error (K : ℕ) :
      |(modulusIntervalCount d v 0 K : ℝ) - (K : ℝ)/d| ≤ (K : ℝ) := by
    have hNat : modulusIntervalCount d v 0 K ≤ K :=
      (card_filter_le _ _).trans_eq (card_range K)
    have hcount : (modulusIntervalCount d v 0 K : ℝ) ≤ K := by exact_mod_cast hNat
    have hdiv : (K : ℝ)/d ≤ K := div_le_self (by positivity)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (modulusIntervalCount d v 0 K)],
      by linarith [show (0 : ℝ) ≤ (K : ℝ)/d by positivity]⟩
  change |(modulusIntervalCount d v 0 N : ℝ) - (N : ℝ)/d| ≤ (M : ℝ)+(P : ℝ)^2
  by_cases hNM : N ≤ M
  · exact (prefix_error N).trans (by exact_mod_cast show N ≤ M+P^2 by omega)
  let K := N-M
  have hsum : M+K = N := by dsimp [K]; omega
  have hsplit := modulusIntervalCount_add d v 0 M K
  rw [hsum, Nat.zero_add] at hsplit
  have hK : (N : ℝ) = (M : ℝ)+(K : ℝ) := by exact_mod_cast hsum.symm
  have hs' (p : ℕ) (hp : p ∈ d.primeFactors) : d.factorization p ≤ M := le_sup hp
  have he := modulusIntervalCount_error d v M K hd hs'
  rw [hsplit, Nat.cast_add, hK, add_div, add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (prefix_error M) he).trans
    (add_le_add_right hDR _))

end PrimePowerRemainder





/- Kernel-checked divisor witnesses for A113257. -/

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

private theorem residue_cast (p n : ℕ) (hn : n ≤ 500) (k : ℕ) :
    (residue p n k : ZMod p) = ∑ j ∈ range k, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j)^2) := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    have hexp : 2 * (n - k)^2 < 16^5 := calc
      2 * (n - k)^2 ≤ 2 * 500^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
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

/-- The rows left without a divisor by the bounded factor search. -/
def missing : List ℕ := [57, 106, 118, 137, 217, 221, 266, 282, 330, 334, 358, 397]

private def rowOKWith (limit : ℕ) (gaps : List ℕ) : ℕ × ℕ → Bool
  | (d, n) => if d = 0 then decide (n ∈ gaps) else
      decide (1 < d ∧ d ≤ 11813441 ∧ n ≤ limit ∧ residue d n n = 0 ∧ (5 ≤ n ∨ d = 2))

private def rowOK := rowOKWith 400 missing

private def rows0 : List (ℕ × ℕ) := ([2, 2, 11, 13, 2, 2, 3, 64667, 2, 2, 3, 7, 2, 2, 3, 3, 2, 2, 61, 3] : List ℕ).zipIdx 3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows0_ok : rows0.all rowOK = true := by decide

private def rows1 : List (ℕ × ℕ) := ([2, 2, 5, 3, 2, 2, 29, 4073, 2, 2, 229, 113, 2, 2, 29, 5, 2, 2, 11, 23] : List ℕ).zipIdx 23
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows1_ok : rows1.all rowOK = true := by decide

private def rows2 : List (ℕ × ℕ) := ([2, 2, 3, 2657, 2, 2, 3, 5, 2, 2, 3, 3, 2, 2, 0, 3, 2, 2, 5, 3] : List ℕ).zipIdx 43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows2_ok : rows2.all rowOK = true := by decide

private def rows3 : List (ℕ × ℕ) := ([2, 2, 23, 13, 2, 2, 17, 37, 2, 2, 59, 5, 2, 2, 5, 59, 2, 2, 3, 29] : List ℕ).zipIdx 63
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows3_ok : rows3.all rowOK = true := by decide

private def rows4 : List (ℕ × ℕ) := ([2, 2, 3, 5, 2, 2, 3, 3, 2, 2, 7, 3, 2, 2, 11, 3, 2, 2, 149, 5] : List ℕ).zipIdx 83
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows4_ok : rows4.all rowOK = true := by decide

private def rows5 : List (ℕ × ℕ) := ([2, 2, 3499, 0, 2, 2, 13, 7, 2, 2, 5, 167, 2, 2, 3, 0, 2, 2, 3, 31] : List ℕ).zipIdx 103
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows5_ok : rows5.all rowOK = true := by decide

private def rows6 : List (ℕ × ℕ) := ([2, 2, 3, 3, 2, 2, 53, 3, 2, 2, 157, 3, 2, 2, 0, 5, 2, 2, 7, 101] : List ℕ).zipIdx 123
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows6_ok : rows6.all rowOK = true := by decide

private def rows7 : List (ℕ × ℕ) := ([2, 2, 5051, 7, 2, 2, 5, 5, 2, 2, 3, 176321, 2, 2, 3, 4057, 2, 2, 3, 3] : List ℕ).zipIdx 143
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows7_ok : rows7.all rowOK = true := by decide

private def rows8 : List (ℕ × ℕ) := ([2, 2, 71, 3, 2, 2, 7, 3, 2, 2, 17, 5, 2, 2, 5, 7, 2, 2, 23827, 17] : List ℕ).zipIdx 163
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows8_ok : rows8.all rowOK = true := by decide

private def rows9 : List (ℕ × ℕ) := ([2, 2, 71, 5, 2, 2, 3, 19207, 2, 2, 3, 11, 2, 2, 3, 3, 2, 2, 193, 3] : List ℕ).zipIdx 183
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows9_ok : rows9.all rowOK = true := by decide

private def rows10 : List (ℕ × ℕ) := ([2, 2, 83, 3, 2, 2, 17, 11, 2, 2, 5, 19, 2, 2, 0, 11813441, 2, 2, 0, 9533] : List ℕ).zipIdx 203
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows10_ok : rows10.all rowOK = true := by decide

private def rows11 : List (ℕ × ℕ) := ([2, 2, 3, 107, 2, 2, 3, 11, 2, 2, 3, 3, 2, 2, 20113, 3, 2, 2, 4836977, 3] : List ℕ).zipIdx 223
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows11_ok : rows11.all rowOK = true := by decide

private def rows12 : List (ℕ × ℕ) := ([2, 2, 37, 11, 2, 2, 5, 5, 2, 2, 31, 7, 2, 2, 7, 5669, 2, 2, 3, 23] : List ℕ).zipIdx 243
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows12_ok : rows12.all rowOK = true := by decide

private def rows13 : List (ℕ × ℕ) := ([2, 2, 3, 0, 2, 2, 3, 3, 2, 2, 773, 3, 2, 2, 5, 3, 2, 2, 11, 0] : List ℕ).zipIdx 263
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows13_ok : rows13.all rowOK = true := by decide

private def rows14 : List (ℕ × ℕ) := ([2, 2, 23, 5, 2, 2, 5669, 41, 2, 2, 7, 7, 2, 2, 3, 41, 2, 2, 3, 5] : List ℕ).zipIdx 283
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows14_ok : rows14.all rowOK = true := by decide

private def rows15 : List (ℕ × ℕ) := ([2, 2, 3, 3, 2, 2, 37, 3, 2, 2, 5, 3, 2, 2, 67, 13399, 2, 2, 179, 7] : List ℕ).zipIdx 303
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows15_ok : rows15.all rowOK = true := by decide

private def rows16 : List (ℕ × ℕ) := ([2, 2, 5, 43, 2, 2, 191, 0, 2, 2, 3, 0, 2, 2, 3, 5, 2, 2, 3, 3] : List ℕ).zipIdx 323
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows16_ok : rows16.all rowOK = true := by decide

private def rows17 : List (ℕ × ℕ) := ([2, 2, 41, 3, 2, 2, 5, 3, 2, 2, 11, 11, 2, 2, 131, 0, 2, 2, 5, 149] : List ℕ).zipIdx 343
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows17_ok : rows17.all rowOK = true := by decide

private def rows18 : List (ℕ × ℕ) := ([2, 2, 8297, 17, 2, 2, 3, 399281, 2, 2, 3, 5, 2, 2, 3, 3, 2, 2, 457, 3] : List ℕ).zipIdx 363
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows18_ok : rows18.all rowOK = true := by decide

private def rows19 : List (ℕ × ℕ) := ([2, 2, 383, 3, 2, 2, 31723, 7, 2, 2, 29, 349, 2, 2, 0, 31, 2, 2] : List ℕ).zipIdx 383
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rows19_ok : rows19.all rowOK = true := by decide

private def table : List (ℕ × ℕ) :=
  rows0 ++ (rows1 ++ (rows2 ++ (rows3 ++ (rows4 ++ (rows5 ++ (rows6 ++ (rows7 ++ (rows8 ++ (rows9 ++ (rows10 ++ (rows11 ++ (rows12 ++ (rows13 ++ (rows14 ++ (rows15 ++ (rows16 ++ (rows17 ++ (rows18 ++ rows19))))))))))))))))))

private theorem checked_append (xs ys : List (ℕ × ℕ))
    (hx : ∀ x ∈ xs, rowOK x = true) (hy : ∀ y ∈ ys, rowOK y = true) :
    ∀ x ∈ xs ++ ys, rowOK x = true := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

private theorem each0 : ∀ x ∈ rows0, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows0)).mp rows0_ok

private theorem each1 : ∀ x ∈ rows1, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows1)).mp rows1_ok

private theorem each2 : ∀ x ∈ rows2, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows2)).mp rows2_ok

private theorem each3 : ∀ x ∈ rows3, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows3)).mp rows3_ok

private theorem each4 : ∀ x ∈ rows4, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows4)).mp rows4_ok

private theorem each5 : ∀ x ∈ rows5, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows5)).mp rows5_ok

private theorem each6 : ∀ x ∈ rows6, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows6)).mp rows6_ok

private theorem each7 : ∀ x ∈ rows7, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows7)).mp rows7_ok

private theorem each8 : ∀ x ∈ rows8, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows8)).mp rows8_ok

private theorem each9 : ∀ x ∈ rows9, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows9)).mp rows9_ok

private theorem each10 : ∀ x ∈ rows10, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows10)).mp rows10_ok

private theorem each11 : ∀ x ∈ rows11, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows11)).mp rows11_ok

private theorem each12 : ∀ x ∈ rows12, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows12)).mp rows12_ok

private theorem each13 : ∀ x ∈ rows13, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows13)).mp rows13_ok

private theorem each14 : ∀ x ∈ rows14, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows14)).mp rows14_ok

private theorem each15 : ∀ x ∈ rows15, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows15)).mp rows15_ok

private theorem each16 : ∀ x ∈ rows16, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows16)).mp rows16_ok

private theorem each17 : ∀ x ∈ rows17, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows17)).mp rows17_ok

private theorem each18 : ∀ x ∈ rows18, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows18)).mp rows18_ok

private theorem each19 : ∀ x ∈ rows19, rowOK x = true :=
  (List.all_eq_true (p := rowOK) (l := rows19)).mp rows19_ok

private theorem checked_row : ∀ x ∈ table, rowOK x = true :=
  checked_append _ _ each0
  (checked_append _ _ each1
  (checked_append _ _ each2
  (checked_append _ _ each3
  (checked_append _ _ each4
  (checked_append _ _ each5
  (checked_append _ _ each6
  (checked_append _ _ each7
  (checked_append _ _ each8
  (checked_append _ _ each9
  (checked_append _ _ each10
  (checked_append _ _ each11
  (checked_append _ _ each12
  (checked_append _ _ each13
  (checked_append _ _ each14
  (checked_append _ _ each15
  (checked_append _ _ each16
  (checked_append _ _ each17
  (checked_append _ _ each18
  (each19)))))))))))))))))))

set_option maxRecDepth 8192 in
private theorem tableIndices : table.map Prod.snd = List.range' 3 398 := by decide

private theorem not_prime_of_proper_divisor_row {d n : ℕ} (hlo : 3 ≤ n) (hn : n ≤ 500)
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

/-- Every index from 3 to 400 outside `missing` has a kernel-verified proper divisor. -/
theorem not_prime_bounded (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 400) (he : n ∉ missing) : ¬ (a n).Prime := by
  have hmem : n ∈ table.map Prod.snd := by
    rw [tableIndices, List.mem_range']
    exact ⟨n - 3, by omega, by omega⟩
  obtain ⟨⟨d, k⟩, hrow, hk⟩ := List.mem_map.mp hmem
  change k = n at hk
  subst k
  have hcheck := checked_row _ hrow
  simp only [rowOK, rowOKWith] at hcheck
  split_ifs at hcheck with hd
  · exact False.elim (he (of_decide_eq_true hcheck))
  obtain ⟨hd1, hdlt, _, hres, hsmall⟩ := of_decide_eq_true hcheck
  exact not_prime_of_proper_divisor_row hn (hn'.trans (by decide)) hd1 hdlt hres hsmall

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check57 : modPower (a 57) 3840 2 (a 57 - 1) ≠ 1 := by decide

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem not_prime_57 : ¬ (a 57).Prime := by
  have hsize : a 57 - 1 < 16 ^ 3840 := by decide
  have hcop : Nat.Coprime 2 (a 57) := by decide
  intro hp
  have hu := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  change 2 ^ (a 57 - 1) % a 57 = 1 % a 57 at hu
  have hcheck := check57
  rw [modPower_eq _ _ _ _ hsize] at hcheck
  exact hcheck (hu.trans (Nat.mod_eq_of_lt hp.one_lt))

private def repeatedSquare (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | j + 1, x => (repeatedSquare m j x)^2 % m

private theorem repeatedSquare_eq (m : ℕ) : ∀ j x : ℕ,
    repeatedSquare m j x = x ^ (2 ^ j) % m
  | 0, x => by simp [repeatedSquare]
  | j + 1, x => by
    rw [repeatedSquare, repeatedSquare_eq, ← Nat.pow_mod, ← pow_mul, pow_succ]

private def baseTwoPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => (repeatedSquare m 16 (baseTwoPower m f (e / 65536)) * 2 ^ (e % 65536)) % m

set_option exponentiation.threshold 65536 in
private theorem baseTwoPower_eq (m : ℕ) : ∀ f e : ℕ, e < 65536 ^ f →
    baseTwoPower m f e = 2 ^ e % m
  | 0, e, h => by
    have he : e = 0 := by simpa using h
    simp [baseTwoPower, he]
  | f + 1, e, h => by
    have hlt : e / 65536 < 65536 ^ f := by
      rw [pow_succ] at h
      omega
    unfold baseTwoPower
    rw [repeatedSquare_eq, baseTwoPower_eq _ _ _ hlt, ← Nat.pow_mod]
    conv_rhs => rw [← Nat.div_add_mod e 65536, pow_add, pow_mul']
    rw [show (2 : ℕ)^16 = 65536 by decide, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem not_prime_of_fermat (n f : ℕ) (hsize : a n - 1 < 65536 ^ f)
    (hcop : Nat.Coprime 2 (a n)) (hcheck : baseTwoPower (a n) f (a n - 1) ≠ 1) : ¬ (a n).Prime := by
  intro hp
  have hu := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  change 2 ^ (a n - 1) % a n = 1 % a n at hu
  rw [baseTwoPower_eq _ _ _ hsize] at hcheck
  exact hcheck (hu.trans (Nat.mod_eq_of_lt hp.one_lt))

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 0 in
theorem not_prime_106 : ¬ (a 106).Prime := by
  exact not_prime_of_fermat 106 4141 (by decide) (by decide) (by decide)


private def extendPower (m seed : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => seed % m
  | f + 1, e => (repeatedSquare m 16 (extendPower m seed f (e / 65536)) * 2 ^ (e % 65536)) % m

private theorem extendPower_cast (m seed : ℕ) : ∀ f e : ℕ, e < 65536 ^ f →
    (extendPower m seed f e : ZMod m) = (seed : ZMod m) ^ (65536 ^ f) * (2 : ZMod m) ^ e
  | 0, e, h => by
    have he : e = 0 := by simpa using h
    simp [extendPower, he, ZMod.natCast_mod]
  | f + 1, e, h => by
    have hlt : e / 65536 < 65536 ^ f := by
      rw [pow_succ] at h
      omega
    unfold extendPower
    rw [ZMod.natCast_mod, Nat.cast_mul, repeatedSquare_eq, ZMod.natCast_mod, Nat.cast_pow,
      extendPower_cast _ _ _ _ hlt, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add, pow_succ 65536 f]
    have hpow : (2 : ℕ)^16 = 65536 := by decide
    rw [hpow, Nat.mul_comm (e / 65536), Nat.div_add_mod]

private theorem composite_of_split {m hi lo r : ℕ}
    (hcop : Nat.Coprime 2 m)
    (hsize : (m - 1) / (65536 ^ lo) < 65536 ^ hi)
    (hhigh : baseTwoPower m hi ((m - 1) / (65536 ^ lo)) = r)
    (hlow : extendPower m r lo ((m - 1) % (65536 ^ lo)) ≠ 1) : ¬ m.Prime := by
  intro hp
  let E := m - 1
  let K := 65536 ^ lo
  have hK : 0 < K := pow_pos (by decide) _
  have hr : (r : ZMod m) = (2 : ZMod m) ^ (E / K) := by
    rw [← hhigh, baseTwoPower_eq _ _ _ hsize, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
  let last := extendPower m r lo (E % K)
  have hf : (last : ZMod m) = (2 : ZMod m) ^ E := by
    change ((extendPower m r lo (E % K) : ℕ) : ZMod m) = _
    rw [extendPower_cast _ _ _ _ (Nat.mod_lt _ hK), hr, ← pow_mul, ← pow_add,
      Nat.mul_comm (E / K), Nat.div_add_mod]
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hpz : (2 : ZMod m)^E = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (2^E) 1 m).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hlt : last < m := by
    change extendPower m r lo (E % K) < m
    cases lo <;> simp only [extendPower] <;> exact Nat.mod_lt _ hp.pos
  have hh : (last : ZMod m) = ((1 : ℕ) : ZMod m) := by rw [hf, hpz, Nat.cast_one]
  have he := (ZMod.natCast_eq_natCast_iff' last 1 m).mp hh
  change last % m = 1 % m at he
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] at he
  exact hlow he

private def prefix118 : ℕ := 0x15f545c62d706055067a2179e6eff81d8a6111f490c80f507d3653b535036f7a01e83ef09a92a947ad060cfa9d8e334a8fed06164ac5f5b212c9430dc20a5b3e73da7713740844b51cadc697bee438fcde81822a25d65c0b6e99b04dfcec6cb45af6f9f87fa8f888679f65682bffca6b798be76480405f686f7de229a31c991466b60b6f2e6e94c7af5c7041a5237087f72d0b73bf0c0a9e9f5aeaa22eba2aa2ffa7fd7f85a187e147fe0a843ea8c53be6caab38ad9783c9fff4fd955dbf9ad20adb144d2169bd18610bb145bb60c76ec454c9ef398512d9d4bb6bf8a8c603a90447f4141bafd25190cb3a6be0cfcc9a2aee553d30fb7b0f26fc98212e452b61bb2530131db4fbb0bc8257640c233fa5a2a4e4d52bbb5b6128c0c8655dac96b791a7ed55301ab42a81153f1493c6c854179fe23cacdf168012c4307bc90a37d7e2aca8dcb35fd194ba2c9f045bb62d7aed429942fe0a29e1746e925a51c1f8dbea397484bec0b20029895fb1d6f4f1b1770b3dcf6c46fa409e16d5f7a73ab45d0f1b01b2185b357bb65647acb30961f9972b1dc1cbac4cf5c9e6bddc8fe93bab6fbc8725687f8edddbfacb1ee7a409c6805ea54df1c52e5e3085ace2c8f4611ebc7144ff55142abca9e8971c22ad8fa82437668184f31068d0a7579cede8745fe9c27dc626dd7d88ca856f4f6dbdc9c4e03eb7539d4d83ca4fb2d27876d8ed976ec8511a5b13d94f37a954a7a0fac140069d0f21dbf756c7ccd2bdd672b5c7c3f8b97f7f31683488d3fff2ab09e17ad2db66ec2cc32df28c5b9aa16e0a06200034390fa678b6a2d0f08befa959f41fb193fa9b5dcab2b475390c9ec4524d109ccc950e48f35f001b133f3bb3af4ad67a442ccdebe175b133f480198deaac5646804acc6c1d6237936becd3d6db1848837ec4bc2f916fa48c137e9f7adba8cf0cd4f12f3ab12fffc919f9d5bdd935bf99f6d9b436a6eafd247abe3d5298a621d416bab56e67fce02e6e11e7ae6b1b5b0da60b2f67a48072788dd23c53c5ab9084c3c7925598589585a335451623504278f004cfb22d8e45b5e9cf14ed38b8c2f77de5afc78a21731de9097346dbcd3839c598ba0f0d3fb30190cd18fcbacfa5d1a076e1806b9eddb31d78fe817f6697a38eb02d459182c6c5bfd3987e61b7b4782484c52954dafd284fc68030ad497e75c2226a986dbc1734de7940b3b3aa04485258051a42939bc8eef8697564cd45ebcf56bd93ecd9606eda2dbf49c2d1e1cb89ae6b6959badb7bd66dd3b05d2bb5bab3610bb063b7fdb31903af2f275c31efb7d6c247aa0163571255e67c157bcccf070c64349724c99e247d723084046edd9fef8bb354e7cc17a96c4c426ea7af5b948cfe6a4a6b1245dd66481953edb6ec1e63c6055c6e7c8f3a0734e62ba14364001b53c2e869471323dbca09487e375cbfe8dd8910b583d0bc904d4e8533a2204a9d60e3fada4d638a5cc76575d501a00f4cd5ce2ec13366ec2bd50edb916120654f35df9b19685db0c2678314d78d0394543c70e5e7179decd776c62cfe33349622cff2b9267b2193e1e2d226b997d33d8862b133fa1ab23d097d77ac73945ec8b86ecf372c9b1a04caa5f855e5c782e0b9105807267928a83214d945ff719826e790ec5408c28738d8c43443f8f02911116adbb9656ee778bcd2e43963862ff069ab6a542ae82ea770159509742ad1e7b018eda44230ceb2c68d3adf37fdbf19855cef86b988c4350e7c571d6f2d50656df201eec911d705eef720906fbe429653e1cf1e4d4cde5b4ca3a55ada66dd5f2a6852aa1591e560011bbebe6d49fe8a33d9f700f010822b3d41e876efb2c5124544b51d72f08111a62366410120aa2c715987938ec3e4d2099406fa84e880abfad3658f7c249470a377dd36bb440c8fa2cf1ffc286caf448430b3a5718877719fe7cf0b9e41c15e366bf33becc63da9e0f0c3048122968ea91b785aae95b066b8d0501b05a62fc632cc9596814c1d7557947b7e2fe143adfe48750e4b916b4880ae3123a8194ee489983690cdd0d305c8b10439e5f85bb9ca877e3bfa58339e61de8ad864f87eeef1e84162957ffd7ea59777222700fb3654e572589f1782d419d297d2430eb1248fd937eb6c73138a9fa13ed68145decc4d665254387063b9aa871cb0a3ef2bc078478edcd0bf36dd8292d90ea18a92a50da589ced8580f9b1bdfd03fc3701ef26c29276285bc6d72717eab8954c1d4dde0f2f39c7d2f127d213256d08150093215986f10bd3b5493012c357f9f35876b598c6047789faa934e4668141060787eee52882c2dad8c6844e63ea6cbd6b6d055786a9f1b28e648dffb1d814e3e5c4a6aa714a99bb5af778e99d8a7dbcf7bfd1eee05d371f2d71db1dd19759c04a02d49d954ccd0dcfdf9d396309bc261aa96b6484a919e50988216f8c09c4222475f25a9a626ea63d26ebd64a6017c99127fb8788be151e7a29cc1b3d9d696a807a100162b2c6cc7e6ee82c34b622959e971b04857c1ecbe1cee7c3baf462b6306f4218e2e7061afeace0fcfda402b9678e0924c612f23f42d7c8a095a34490b290fdda6815c6e65378dcc5279b558718a675ca1ab82fb0a412310a3bc9c075bfee1e31efe7b7af563685a1098bb465f494ba693a08ab7f665679c0d0906d4745e9f08772983990c34e24967d98fd6b0b81339c9f22cfb6f7724683b4fac7bc3f70da15ed6d7cb6bcfc58ab81a5a3b092afd48b9af656f4b72c845bad896d02afbe813bdb3f2fc31d4b3b29b75da2b8b369d9afacc857aafd5f9962becac3e4056a636a284385d2f31a122de7fc02136bed2762d9b9dc77ff0739de7a9ff6ad61e32be0723a16e6294fd8d1e6c166f5f96b92e587dfcccf2bd169529e6925f358b9e2146aa9976c11f49c894f83f678a85cd84041d1617722fce12facc4ea2c2ceb5cf26a8965c16218fa80546fae180efb22926c2720939c01a160cf67e7e277c9d0d9c65611b505ca0fa7d67810e43f89ec8151e5b492ae6ed73d2176da446a98f533f41d8a5293dd1f5ae248a4125205cb6934ec28f343a46ebae541f92ba0f0c91879cc7c0c60fed08c0062dd633a810d5de5324cd0a3acc3c4058063c8359a0686b320f24a2749cbc61e780f45104e193634fa1adca8a8e610710d6f9e2dda0c7b01015190ae0810a75a9b028e59e60755d692ead1a5eff3a2f3f2351666edaac80066d162d7dc2b9fcf181f2f7f5a35811515ecbf2fd5796cf328417d4f5f2e32c91ebb38df445b1b1edc6d933f57022626007423d85b66bf84a0bc72dbb96eb08bd992b7e590ee2d53e34c9323655884208a7f160eca184e2219596599de316e8e8fc4b9a7131237fb20fd5b31497b4fbfa72d98164d1ff6fb7957d1c23c3899d0de1d3f4345c55186cadb8fa2a026edbc8d8a2f0cc9e41ce643c6b0fc28d5e30c544a0e3531f80276ebf460a7748d44b4116dec11942dbb80950c82b3fcf20b3f09aba9270339b20e55f0d4e02ca50d5cc89416987778d519e78797ff59ebe5e1c017d62cff5e81e2ffbd9c81056a091bbadc04e96372958626b37c7aebf18261921a415a42a34a1cc983ed060e5e267d7fb0da1ba5da6fedbeff4fe9bf060a9176a8e1044b4a0f0beef96993ce6e500630324b9039e05217ca8616bdb2f650632b02a32d8151e8b3e67a5d7225a31bef096b7aaa083bb87d36fe0ebd9375f3226d6b925852eb763a13d1709939058ab8131bb7afcfad56ce03224ceb29a69fd18b2c4ac09931bf9e4dcde98c819b998c45adcb9efd432ae8b641295d5c6c39e5207967f389c75fe590c8093ca065e2b6ae78bf45bcf689bad59fff7a3e2c54034c28e2642849a24970f67e7eac791a89d4ca9ff34f74e649d7a41c422d96f0bbccc263fe7bffc5abf52966b29b900bc963c0bfa82c698727425adfa05230e7aae8fd1d6179e5ba2a086d3bac2fefa462f141b3cb914b910c6035c32392bccd9ee3983ab2c2f14aaf57849ba2c15a5aadc783568d4667bdb7159c545b168450b8d572a9a8e94efe9f5473b191a33fbefe7452deb732bd89a437c41f1e997664b86601d9d318e203f8b4ee4b49263fa6bf8ae70b84b83965e043410635f59cf7e555fe7b5289c320e0ce5e8a5a0b7ab14ab5ccaee50b618e20a493316e775a6d3b5bfd47d757a5bd815528a5b3c5015b4101703d2c4e74b38763256b6fd1cac559fdf2397550c7a44f30610111435045dec30d4cc4f228d391364a904d472da491bdaacc340cebda4a0692783ab11eb1ec98f1896df41fc910e70e8ef0e3e08464b997fa8113cede880070f4f221ad6114cbf62895a06c7aa82a20bd92a50f5d74b2bb1f094a8a49b47282b9ccc9f53e51dc373146fe02797e8165623ac5c6520d86d4a4af42b14af5e02723fdaa9ca9722223697580f8874a3a3fab4f2b3d1a4095419e16f4753ef5841aa9afce76b0315d54aca28c18a19e820efd409b1927b78b57ecba011032bd7b6991d29d1dae25c55698be696a2583585bdf07c004a1142ff553a4ae75f4608c13f317c49f6207321b0e4adb1b59ef305ea826d14a98f1fc14c2e1afae55b978cb48c720aeddfc82cc4dc9b1e027e81541653ec3b93701c1c8188a893f253eca3b44c5486dcfab77f0acab2f2527ea546d830536e6a7a662ff33a502a10c19537b275a84f6eae7f1544f1fa8f0f6ff02a78a6563815f2f2e9d47f2efe714d48c042ca29e95e69775dcedc355086469c2a5ebc950ed281dce33853c2327177030b897d2ec7bbf0f16d8df3d8a4181bdc7690bb7a15d93046da4103761712332c366143ec1653188c98f2f57a585425be513648f7b9c4f3ac18516d907dbf6b112426a381e3f056be438d64a006b38d461d8d66b185c92f37d58e76f3c8b13930b79d243fa56e3d4520091e213629ba3d0371b42301a1b2ffa907cf2ca777cb041ec29c58f3d245c2b423d42851940722beb0b0a2eaded9873bf4a7f3354bfdf95608d7ee8f76ab369580a29e27b69c10b750be4534f729101b9a61935b5bd79f67d1bc6042cd83d924c8604e21f9b5bc0471dabad6c122dc6bf72c5f4390b14b8ce448b487b0df7fb32c8e55b15f480043bb5f8120a954ca4ac58f8b3c412e374e08ba99d2cf8c02b50deedfafda0ea782585a75e4d469d5adce8337c420b1a19a26269e71259f8aea1e099a2e6ef2c377866fd11337553283090db183208a8d4e410f832867d5769359931c5a912d07ed827acc98b5929ee149bfd304d3a8a6b46a502e3b1ebd281d03de374ddcf781f0e27a2a59280a70e5f675d478ba27c71030b1f08e1a489b57dd39140d1837aab7d47e5493e18f75de799b9f16f5a5c2e3754d261abe665ea11923cd0b485f18c35e98cd8dee9c90e732eda1ef78d33eac8be9ae9f12e8e03d0168f6a765e81662c01a8b12c40f0878322584e45bf214ef45fb1d94f022db47cf23675f170a05e31628ed401e84440a5f8a5f7a405346afa8808b0c6ba39cac8c74bbbbabc5de5a682ba6b3100c6465e4ca13ae43461176983f60532a7db4d44c8cf722edd331a3dda8b1ad848902995b64d80cf709cf30650f44f7ef51ad4752db8daad0046891a1040899160b9142f0672f94cb7d9f414a859a5b171191bf1d5beade7942a36347033428d9f8b065226d8443b3b48f8cc36e0a18e2e60555cd6d0272523a8014a082bdd2e4ee3f22bcf4e883010d4ce95fe5d5141f800f92bf14d557f9d5809ebaa402fbd215302c62d50332e83f06ec63a7847a88e8f5bb72557a7e7037bc074cc43682b894029274822f504692686ba00a885046dc1927a9acc1a4dd562339ef319dc172ef824fa10a4a53113862327dabe706973b4494aa2650c4506ad6f6247fa2021b28fb84759c0df1b6f052e654a07ba70a18e3c6fc464b9d6039ed0f983aeb4324c0d686f40d62172b4ca01b545e45d26c058a00a2f5d8de3a9aeb5de465c4da45d7e169087db93684a5acb0fba5d152d943e373d8d51da7c969a9f883e04f113f41311e56155f59b694ea5f7387d41ead900c64b6b4758292ab038499234809383f5254c8ce91f3255511edf994c20a50d895d335003bf85f03e5bfc006c162b747038fb4e961e60d8042f5211519351052609654ac51071aabe2f97f6f44d1b67feaecd60db54dccde2928389bd78ffbf8a95aa135abda80d765fb3398e381f03887ec856e54ec9e8f4e14d2fbd55cbbd086f0ce5a5c63d87845b874cc0f2a4912e56e7d2fd1d349201854f478e8fbc97ab199acfce775b24f7820c12fdcb8769d519ec3b76c9a6ec8ac3001d74d2c26cce0ac0052ec69e9b4419b2e8b05bc9245a847ae63436c693269ba4211362df48e14b174017cc1bd7219421368a8277e60da570beafd6b3d22208755e5808132229da229c35edf2e420874ecba2275d8235f4352916763ca25235a8c53584a4d484b9113975e364bceb40ccc0b1cb9ba12db7bf81c2ceef4c927c344620bea3e80d179a4f3d299a009ff710228c25299502b5cba6c33a1ac1842b093f77ee526a691188067812b39f53579c0684c2843743194720543bdb24cbcc52b1c40259730a9522f8acc8b6e12587c8576b5441844147b43d88978818fc9d5d5b9fe5f53e2261a3e97151f0dd2c0d6da668cfcd00055409a49d274e87d185434a60777dc0fa5f31a3fc56c3178925d741fd1445a6b196ff3dd34baf1fca92d8efa54df614bdb662cb87c766c6b8763fdb3ac9947336045f200fa609e96598e4a2362574356677c2898552975f3043d2e5cafa12ca9d8bdda257feee202f74a9513f4874674d3984b3e24079e7536c0f8df8c85d718db39461e66674f10b9c59210998b7c1569f39126eaf7e4a6e5bad8cfca9b8d25993395ad08b65978305562fc0449623b623023f06cf8bcd8316413fdd29af8c53a04bb87b19f6cb7ed3c52b3901e334586bf4a08462d73e5939039b4ad603f318f80c04a2005a01b8ec5437af805651244950420b7e654050b67b28b212bc871b66aff6c283e10c327a348c75e4a84089b7957ff7930da3d9e940a2ab2304c63e4cf34805a2e6d6328af8972c7d04ad7c63962cc96a8c87d4f7938f4f9692236e0d29c3e693378ef33919ef6e76e645d1109dc5139c201d34020df0b1bcea937d19dabb08b226b2fab75fb55d510bdf27d64448e7aa29ff3cd11b954d20e72db5b038103a340e433e2c2a366d7ff27a46c4b5a1280a537e4ab3425c8e7e2f2017a206f096e46d2f7e17055cfba481ce8af562dc1a73a2c4273f14e4f474e50795ee3ecfd5466598fc99bbf99957b268b231f7b27cf47234bb2bf6d9fda871ed7e0da432d60c5ef8ef6d26a4699e5e145d67b6d869986520457e882a726be762fcc2138e8d1cff70b4b662a673a051669d53e2a6ee00da84ea5c8a023465bc7734294947c94f4bf13c55558ed8b76cdad927bad73e8b5b448854fcbfc5a8c119d70e946874382a2061051a23fbcc7b5cd7f8e4c76e3382ef4595850142e8d2ec43cb1b9a3c4e81d66aff63739ab6cf23e81578a9e4fa9c09666a7925d39c138a8424b9d97c53e2cff167cad26179801741efe130942814b2a06891edbb3c4c6de07369e85c3cb19e1b1e4176c3c12958095b91c427f98368393438f43e10d1a350048fcd962b7e37b871775230e8b598ea4b16f81205cd2263ed57b025efa21f2f6d650f624f6954215c93711d6664c5cccd57bf6f8e7afdfd84e2f17c4266c5804dbd52e6637477fd09ae3063530c956bcf889b7122dcd7c7f47d21bf9d284fb77979b4715a9d6ba1b70ff5acd9a0518e19ce7174d455aaff11920f930d5c55fd27a627022bcbb5ace5244f5053dd41a7dd99cce1b854d8c8e2842d6c92cd9a227e79bd5fa285fcaf27ef89d97acfb62a3f2f2356ff321cda2747a14a5053702d68cc732b83be8b5111d91d5cf274c5a3df341a030bffdf1e0e46269867b46b565251d78e157ed70a567f111cc734587277a270554896d6f918a30486a711c6e0f0c680717c792e14ec7abae9d3889a40f028caec9de2b778c5134e8feaafee0451ae7f63f08cdf35834c4ced57924b4829ac5096ab7b51d507525849ec9ea623ec07770aae2af977ad223463730ab0aa1a3e46fd1c7842bb5d276697827d78c451a695b2723a52b17b1064bb03d3537a1798021787914a2a1afd02f3cb700d9a8fd5409a286cdc930cd4bc3845b01e2878047e905005834c94f97bdef27a4ea42924fda6333b60210602bd7862260181639d7865b8970f2671f2a9e58dbf102d8eb129292fe5e7133189130c1aca6d752870f28b024abcc128ba2d2e4c9945daec3ded4029612bdd410bc6d25b2f510f7bb95144d7601f9a5231cfb4218e7781849042b98352723965a873431ea4d5938fa946bf5dc74bd536cd361d8f5beca506d68d639cb7ca14501edd78bfcbb1489413732194fd8ae11563383b23fe876414e6092002d4c3b268f4babff1aad247178cfdce0750f9b5921652d842b9d3def78c4dea47f911bbe2e061366c541be37ae960be24795382cbd8c936c099b668485c6095a1c4a160e80cc2c6c6857a4047305c3e9d89cc8fdde0b3fa08294e7373a0a5ff0c9f8ad26ada04b472c3f675eedfd9b0de761011e82dd0f4d9f5e9ede94bfe3506db544c266e73e3441607f47b6bdb60ca25afad935ebe47326d45c71c25250a2cfa7373a28693095b628dc8308de7b1cd87cfe7e739f8aa8391e3f0518bab0fd26b3cb3ea5b66e61d4c18c9e5b2399ab379565918784e97485aa97f9a2f1dc5dff33e15d17f18ccecfce4ea0be96218d96e4930ec41c10aa290571d8e5caa0b2d80ca6d2077070f23425e78777ee8b03639078568cb4d091e70aab769a5a48e5ebd7677619f02ef1429a2fa72c5c1337b0579fa33790044e85db12250960557ddf12e4cdfff0919d84a202996e5e1f3f13bb5f5cfda126b0473001acba6d451458cedb027c4066c2d68b737893ea342ea9676d5a060b8188817f75a6456be5a55af71e43c7d7ceeeffb296738cbc3088300fd62f70a268f9cc2a15c9543aa6c6a909c21283edd0b733649965e24fe03755e13c1fcfafd213d9267dbfc023e26d73963e4242c4a3b9b742a63afdb092e63fd35dccb328226980d96f1af1f0294f8c07263eb1b43b65f2552fb57e4f6144515102e92cb4921326235b14a907d8a7cde778159f76ad18075cc6b192cb8caa8cd5564cd398da315efcd69c76b9d7deca2179782a2d777ddbab17a5d11893480372f3e5bce743b4f25fbc310385c653105303b2b258425c8474668651e0158ab2b108e634800cf376c4476e0742171da91812a652ec987293f8e7e7462af5a13e36e92bc613770c39a9ee20f19234a820c622b2ddcfd11197a3569ed949db6f02a99ba480321407aa68df265c424a5fb998504844699141276d7ddd214e7f178e0388ead23488a52789af0c3bd18c5576ac22efaf72c37041908d7f97a37fa106f761b199b4a1a5b757f0d819d4f4243a988fb7d5453c523f4b74d2090686e8cc92098845e3dda3513b5b7d8b30f4c8dc1cc45a78a2901895dbc0f1c994d612c37c50814d228787da2ed98e037b184d3d955b7a3560a10e3dbf0c3b406b060b687adec8bc5721451b5692f41e1feaee2e7b5bc791983a6893f78da7bcb09d3102053c7dd74ca31e7aeb028a45b6529d2e9098a99455384681e8422ab9e0030d15cff3b3b5232568a0f93aeb3b5d9e75c4c64e182280a58cdb520d5725a30f73a326da250314c5073024f4185a46c5bec0e8d1ea4f3b623b2f6243d0ff3282cd6215a437f46c4fc1ee5e109b574d57d787abcd76c992df72830c3c5b5e5e88179e388bfc1a9167372722105a9aca13d84138a27d2bf30a4a1a9a5458b10e1dffbd9b0a824ba274c1a4b37a58f62cc6a71c68fc0187dd4999c82f260a7b9a912e9fc5f39038180e0ab48f222c86f05140d1267935685c55c3b37ef79075beb1d339e5a04428bf40758df18eec965d3d50b63388a15d8253567b22ab00b8bdb0c2bb208561b0091ece2653fe440f8b05c6b463eaed8e4189e9f4cb18a27d33a149981aca1a2e7bfbc5d98f3c0f564f122be0dc0f10968f6956ab81cad646993af7d5cb60a0bde07ee3cb8c1a52809f4b9da8a1cac0924335feb7fa50196444b8281cdf825f8c0714cef65d81e36705b04f1f0e24f8f6f05ae37ab9c48e1748a379741a22413a66fd3572373441a8f29d8221c6b6e33a50f4c5cb86468251c8bd6ba4ef71227f59d4b7d021ea7cb593efda23fda067f35bd4566d61de09c0da8549cf4350dce0c7f3686d31884edb154140e77dd09d5e95b7f17cd3740228fbce73aa4a6454d75aef82a15509335beb5921b20c1c6162f3283b70e21ecc0eec360f3a6d9b69f60c88e7813610bc16c7c4b8df4ec4f311751a2f37b08ded834c3da48d427cd30194a2625d2c71f07255a8cb23f3d961f5acc8c0263280932ff461ad223e829c0d738576d6af44dc4f8a56d04a25766e251ac53bc5ee159a709f8934fc642387bac5548cc4538d504d9737d0261cef7b635108e8b59646e58db6820c8481b4cddea632cb74b1f78c85c28edc5e9d674db3d9d9bbd94d1d4d3618d374ab73b38a2e8587f95f4873ccf036a7f49c9467a9a00ac242b2cc7e80179d984242b88f00ca4d52e8330fe98c59081e259b63efa549359bf29f6294095a5b459ed0a20c9115198c353888424904841809f115f41efb8a3d0f7eb8d47fe0e67535702df24614fa457944c26c07a433618af6a2cccc5a0e54aa97247a334b361a1b86f9ebb5aab0b225145d057d25e7d7a11beb1f0539b7e46d060c5e72a00e57f7b21fe7cc9223a83b389f45ac04a0ce643e26b3e2207dd5c46513928d87f2db45a9707e1716587c315c7f4bf7509c6d88db39f4496b02cd5f378c142cedfe65b4d56c00749d3a9cbbb39248917bb7ebaa1b4febd85d1d62778f5467fe1580cf2be702480bcbb888dce2571a6be5ab9d9a03a6c8b07a1db1af6e4214b864443143af7ecbd4bd6a192950cfd4e1e70cc111fa3f821c928bc203280c1ec75b8295fca292fb83b3c89ad8bd6b0754bbec87286042b537ef36ed1204d97b7bbbb68b1d2925d93681341eae49f62ef49f4962ea0bee610abbe058dfbcf2c978f73b4d0a7c5b1905483fe3bc81914e50171138937a4edaf80892fadf823005a9f8c91636e1b0b702f6c45c6a05d9cc6450a6bcbeb868267833421c55cf3fb9513868fb5f757cbaab0514b25705046e55c3061d32cd5f549408f634a2374b59685b2297dedd68ec0723cd2e268eb45dc0740993ec38b610b8501b6e7a8f0e218f4ed975d497ccbdea638610906ba4370dc567f0d30b40f54af89a6023784f83c639ecc56f51b7fa870295afe4926f23c65297a5003e6e333573afb5adbb29d65928b0789e6b81a84940e2d05f772018ad9f67ef44c9855ec369e43496da9ffae0202d84ebbe95a79d4f5d1252dfbfab789f45e6e8146ad0a257f5fe45e7713de5de4870c85348c26cabad9edecb6656e2bb7c39fa14c50450d0765669584c5b5111d6592ceca07aabec2e00b20715c805fa12a2cd23df78e14146e7e978d5e788d5c9a573dd2c7e8b8fb295f58d5a57cd5a8ece73ddb524bfb13135055a4bd48b57b0171a8f097fbbb1a00f606f6cc963ee59fa9eca35c98515acf8b72a4965b078a9a39d3cab6f2db43fb8e14f3401a3bb8270df862221c2496d2ee600d0d6fa8a5d7f62c78336ff0597cb4e16e5d064b51b08594ab3dca8a2df6567c7100cc044abd071b0ffae3f2e32310556eeca33f08914723fab10d9d6bb9ac3fe8e63ae8fe2ec342d22584a57d0725270a3a48ed88625b8b1e8bd7150af00d765b1db81b9fd7a3ad98359e87197db846223e697ac291aff99ac78d2a69ddb652f05a0a5df79837659b8a97d1867b9101f9d683102bcb53692d18a179576a85b3c37da6c87f4a5ca63175be695219e557c9b4f8a9c321813ed03f3ec45c9787820ca624e73d37eedbb1dcfe663ed6facba3f6d0e886740add995e938bd77a66f8603c0a3bad6c2a9701651e92d0c91621fc170046d35254993ba4e08918d2515e2524199e58e876302399c5577e661323a95987a80cc5c06245c9bc8c340282457797d0823e1fb25bfcce4e31fa256b86b2e2810a926340fa0aac0b319c46f13def13b9afebc014cb1d785beb9306364b93b4615a2ff425e679cb0a2f0435579c58af6e8926ad2b70d2fe5081a03908beff16ca9ef1cdc7fdacc132be914e9da9be106d6fe3da2320b86e40a651fc5c81a0f6c461c1bf6bec4223f502d99c5a9a01ce14cac932cf9ab281546abda199f9c415ab05c8f7db841137e565975b402abe64ac2e214406ec50546169f79fdb0de8ddce99f4276271d83dc2bd70da2e5ae21da626516d9cc1f9c22f0997c42d23ac1775a1e14bd8062ca0c10af7f7a864c0b1065cde885f61a7725ae47f893700adac4203a25cc554136e6e04224998a2545b79025eb0ae656a4a67f102bf8022e5705c54ecb2f479f3c7875af939e15cb243275cd465fc437f5a05a2f0d28d0c04c8b37b47401731070600971dbbd99ffc46922fb86b338546dd4018b6a8f555c5726df9a96bfe0a963a014f124176685e89dd525dbf375ae34caa899cb1a0180d8bd770ae687165e4c3e269eed8e8ae17e0d143a9a4bc495761e8f842f77a3442fb42f7d4b8ebbb9080eb59ced936e8a848130e9ecdcb48c00a40c45244fbc0fc98a2150953804dbb289b05b897726cf70aef73c671e7c5dcdde35cca63cf8d6bd55807bf60b678bc90ab1eb1c32ef332648ba2a9d4a2d1a747d597868429fadaea1d655aa5848811daf37a5079e6d25334fd7dbd980a59a410eb3fa3aa36525f217073b25fbab9669b00cd69e57b3898507b2b1dd8a825b22f7ab8c40bcafba950a53e93ef418853817d9252eead4e4798af963513dc072dcc0f3112dfab97b82f1114023c35a9295583074c9ddc164ef0cc5bf56e3ecb8ce2d663f3c2670f142e14acfbe04f84985ecbbc4d74613eab98e1ebfae7717798aca94ec48a207370833beac1804c45780094dc7bc93d0f25ff30ce1023ad2ab89cb964e4e812cd57701816f7b0b906017e6611b09bde1885c651d46ee291381929e5d96e5b732b5640e8a4efa1e2bc9f2d85b2046932835db07b5799b04d2b69939189d4d2a29dbf050e08f0aee6844293d1833a4b52d46bc856ad42999d18b81fae2900dc26fdbb83b344ae469d22f5787eab1c20419e1be3c1a9ba196e7786f53375b13cc8d486c2cf635c6dd0da5c0783bf12952e23934f72776422cc607de3dfc35bfe23721574fe10f0b1fd68f3ca2fc59a764b73645241dfeaa572e9a28324f1bb6c59ddce5a0dea746cc65f64446036940e6e73ea5ec7a4b69d4d92301ff882867073cb25a2d5d67b34827e9adf20c84f674569b80559d5e006626d3daccba1443a85dbae50f78ee94bb465d00bc42c20e81dbfc1668ab6df1895a14d2b630eadc7611ee4342a0d35808dbbb99903963f125d1423d5def7b151e64858d928234d3f8524cbb50457d50a3cc54dd38e87832522004caa867ab2206a70e9acc5f755822b5c55eaa6db40e7f0332e0b9a3ef77eea728f75e8e8dd0af7044af75cbe76c197b8ee36a207a44ea234da4867e19280ad24350d1b2d2702f01859ad63ea0310a5145a558131076d996cb1989303bcf1dab487d5d556ddab61d358e24f886f8c57f2131322516f986a0e6bade13b77ac058f35613f9bf640a19da886fe6dd050ff4ecad07dd374d83df480c94afb4d5370fdfb06f9787162d08a12fb0644705ef8ec5308fab43fca0277bdb2b3b5d98e93dbb8fc16769251c8e5469287a8fc48008f97ab6a5690905c25655edf9bba66a1e71790f221ef6e271fdfb5d3569c005851cbef4daf6b285f129bcd975336621b78038aeecfc3f596d7deabda906b9370d4537c3bec15e9e5ce53e9fbd45ac723ac48cd30f1b84b76daf1aed94d0e9885f831a4b6ef43df5ac43a1ba11724e0a4abbfd30f2d1296b8161d0f00071973e02482abc55a65c84598d075ce598b48bcce81018b190353c59113a1f7bd56564e57290a6daf8baaea78e18b949521b7821dc1a8f5e9a08d3f8a394a631587581e3d44c38a927474b619ef263a62145ac69c3184a7607ff989091dabcd17806c341a6998fbf525fd4a2316b7a1af1c3e280bc9dd05ddf535da3550aad6f278efa84fe76c8e11fd5065021722b37719cc2e61dd9004d1de45ebb1d22ee350954150953a1646200fca939aabba4d2ace9b2e0b39ace0447981c9d5782dd9c3697712902e3b8b4e8f5b2463cf01353d23c9a5e3b6485c0e40369c0c6da541865992671b2ec0b3bdbc88ace08ba03a42ad0dd587e664cfef191f76855192d340ec19e31c990f015d17d6df2d6819cb23b438dca1d4d90da06ea4c53340c5aade3a9deaa0b074f0ae0428868155bb4de8b2f1432ac3a7fbbc1d91883faa186989cc21fb635422970c9bb881fefcaf7eb927c78f061b3bc3dd9ebc8ceed2fe97df601950ad3649178f44e74b281eb14cdaa88109111b5522aff7c80d0434dd03db6b4e3aaead5acca12ae7e36899cde560060aa12833b059578e839af45c9dd6353bb32a4164795a1b3592d586a6ace97683ab2ce33c5a8caaec0488b374209da91bbdc3c0fcfd390adc3c2040fd7d1906ff6bed99c16619997a70176dd7dfd436b8b926995da9a0c7648941d673bd3682b1174657404c3efb92b16ba38fe1e6197b16c59df482d54100a7697745c301b1a0c8c87ca7c2f0bec8322083f510d41938ea6271289a17ffdfc05aa37e747af4d9484091c4ee42a2ac78fd2752b070665c3547dae1e1c36dc99cecb2bd5a00cee6064527a1160849bfb757313c7be215c7c819f2dc8afa1169f9c59c9e8c955655d909c2a46e53ce65cd9c2757819553ad80a7b0494e0a3970f2cfef04ca119559c03c7038629199e4c2a1d4dd6f49513e7895a78fd5

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 0 in
theorem not_prime_118 : ¬ (a 118).Prime := by
  exact composite_of_split (m := a 118) (hi := 2659) (lo := 2659) (r := prefix118)
    (by decide) (by decide) (by decide) (by decide)

private def prefix137 : ℕ := 0x7c4dfb77be9a5d40de6d9890229a9c57bbfa05624e7aad137917a59f8aa15f7383303daf7618144da1c22fc3e85d15c36090197b2d4098091f2c874b73550cb66d2a46b2ccb09b17f03ad32f4dad389e58ee08f21472f4ffb51966a73f1e92f7cb9370982535f30229a0f8252bc7dca9b917d5b17b45f451e283019ae7adb60a75bd8027e2d80e3b962efe58326835ef9be61bf8fcc99afb195f1ec29ed4eda0b2ab7a41badbd65149aa93a3c8ac10b7a5f984ca33a1b4531ddda494dac462b734c48cdeed1248dcc5d8dd7d58156eb88b3033a21ca5ff383a3e078f3e793024ab1ae02dc6f6151375f8d93c4da3eb6fdbd9b3e61a8ac62bb7788d39499df1d6b42fa8e1c9033daa627884f1839ac63899ed1b1e0ac7bfc0314e6f02a00a6ae8ba71436b128bedabb00c8861b7108dd37a1c165be2b21c0df9bd92e0015f9fa4950776de6db903db328893bbcdbec2161b68687e66ce2b7ea233525ee198d11b95a706450b7ce66c65d28e6d0c0e786b9ceb9d8833e83e95416e4a78e8141d290163fc4f38afdf530c742b1392b396140ad58cae0f7a0a6851f0085de1787f1fc63f6a0a2732c0d935650994b408497aab277a7677701898967032f3a543ba538b73cd1c5af42fe68d5610adbf50ee30a310cb869083cec1420360b44ebd6cf85744b9d53b40959a06c72e7b6cd3b2b59918f3949be0ad85aecbd7bcfc0da325d4ffb9670ef6ecedb61fb6447dbc234b1aa2ac44bf8a33f5f4a7de689712cff9718331c3568a9e4b0dbfdf859d5a064253e29392aa1c8a1650a22c44d7efb5e158b59ade286833756afa79b3f68bbeeb63befee5b11236e1f24b774e9d858decd1d4fa8cd6195848939593bf54f8269ebb923d3b870abb0b486ba528f3729fbdf3bccc235e9bd8064abcdc8b157a74b388c53646be9de0662525e824ce05f7147de0ab3fd7c94fa9570ada1ca3e0ac01716c1ae1288d4ffe2924580700af2d1a51dd04c685d7a783a4b1228764d78eec44e8517769f969a60cb594571edf7f5bd53f4071f2ac4508a8833c5403835e152435564c3d7e8972c2f404d4ce1cd2995526fd8c143c4854acc99221d269934023652f9bdaecc5b8469f6734eb468354e78bb4b7a138e9a3cf7bcf698fc7a9b9fcf6a48ec36b06ce504fa8aa1a735f23e1637e8ea198e744d6af5616a4308e4aa5fc125a94fa135fb0ac230d6d89c529f3ae3d6f75d15bddb53608bc6eb16f1d062f89abe5e06782a2e7b2d39038a01cdab6991fdf7d4ef02ca170305b29b3d417187d8089ff3a230d0ebbe2cdc40cd661269bf5be0ec733735834e359a77f6cfbbcbbf9412945b545e04d77debde25e588bce4ead31ddf930b4a8e892f8158526a2b3859eff1349e336174bb9ae1cedf4c4d1bcf16107266de3517c5fd73e4d0e31811fa221cd2579547ee8a6af892a87a3cc08f8382b1779cc52d3babe9166fb230b3aef02415d00015cec6256be56ae7a6b38ae63bf5ee30ce80960bfbae1bb2aa3349353144ed169ca26753bfd0e134d4de1bf07f4e3f21278ac46bc66c0884708a02d760b1d9cbcaeb1101f76d10b36cb4af6509473b66aa745a303486f596bb94f6c20a1cabb321802bf3892dc6aa16c6956f28ec1540aed1066d6867a458fd788677e712b4707c5fb4f23135cbc9bcb79c77a9ee6b5480e4e9b858006ef0171a2da1411e9888fbc8c005c41379e6f586af766d5bacc4dd033f414c87190aae34b3ea7dba55cb96400c0186fb3de696cc9d49258c5c6b416e76b2ba14e71700687e1d17b82f2620807874464e262e9c272abbbb4776fb1c4a6cd895793ce5e0b3f08373aace07c7827a984018c9d69a796f6578da41506de1507bfe115f4aef984542b0108ddddce2e58b657fb101b492e3b2e6d3304e48872fd319863196476efbea1ed04e6da0a7a58a4cbbe231b6a6e41a39ed389219689977d882e9592919bf0b9dd7bf1d7f17a6fa9bbc95d824e986f6ffa960cd699314bf8bddd4a80211e1c5e648804f23bc19441b439c8d4afd358d72bc039e284371cceaef72f433f577571d50a47ba7451ab85186167ef1bf116aa3ecfc31141a8d88cdc972a5f0cf28814f7d6ac398490b84dd489441797931db60e4f9c3f32ac6aacd190e029eb9896a93061f004b1d7a066d216922c1e0528eacd21dc2143051b2d16d01ca71daccdcddf1b3f3de27ea9bcc722ecdddca12b833fca05168a1680e9aad206f43b446b396108e144a69c80c6301f9f2c34a877849c4ea085da40c187c21b5a5d2ef35e306120a07ef4503effbeefc863c2617343a2db1151c6ee5d527086f0557ded663535ea5036aaf46be7a3fdfa46f297c680bdb3127598776bb1d17ea21af9c7eb8884fc8d5a080126d1e943f2406f31fb5d45c74ae2fbd08a1199a6e01b429a6813f8c51eee2c6bc6ba05b679b2aa1f5e8d93c6f96a6b9daf1286c5566a71c80d2797757a60b7935d9d7422b9882616ab146aa83abd796a08764c53764f16f2eada8368715779daa9c6aa2e23fa9b1919fde11f558253bffe602baf96c5d05518b597e2f316c2d0de27cc671fb6c8b6075ce24e4e3253dbc0fec1b07c2da746b1d8f276b678114eaa2cec6e9d3c8e21c1594fa237df911fd5be210a147e5b6d35703d45d5cfa315a3e5ae927635232c85fff1edb9c5435cf3faa3a75afd2eb3510a138bc777adc778c9df13921a512afbc02cef2934f836f5c36f0057aff825576d3e915c2d83509360ed38f0cfa1583c0c395e9507776044753ee1a07bf48a4e32fab9e1972a4f88d8517b3843b86ecf470c5a011b1b4e00d6bf2d18aa3f4f2353891bbcf5e2ca496416f877a19a6714253eb460272973ac4e88b8f6ad5bbcae7930f3f4c035b85b7fd4ab1c2dfc0145223015e5e7a83838f46f96d3c80ec987b8bf10abce81d774f5555cad07d5aa370f2f0939edffb63778d85d88bf756a4c32691de4e72bfd43f7536e45358bf40afc0fb6a0e7df660ceee653b7b0f25331a0542d378871b184646774393624880272adbef52a69708d0e325376b6e2d59ecfe9b529e254b45cd58bb1c14aa77ad8471ac1724df07698de7101a82a05ecc54001c143b5beb10fb02c718115b5490b4d6cce7d4d066311b5cc890f6c614371a6f9542d8f96fe2373681b0a4648214462563741ff2571bf391008834a0ee15010f097960fbb8c367c18eeab7975d3f846922b429b4a30ea4ebe47e82f0be9377e026d0c97ad51263cf6275858b22e20cd53d7d1b7f0b4d49143ec73266477efb8f6b77e8290eae2bef05521bd4852236ebbcff2873819f2b258f95a3bb1c33e2c093d908036aaadf7707ea5d9bcf037828ec22a6edf2818a37fa0fa5a184854f6004e366e44658644cee7d64409c3564b3b153206bcb70144b346f8ffdc2f4b9d004c9f226ccfc870aa79ed731ce65d6cffb2416d3cb07453309f22526d3b242c48ad5ff326d9cd7b5106fb786c6e4291a90423006659454733718fe4f8786b9b6b5db0ce22378fdef5617a42f77503a8875aa3880786b22697a24213d41085ca890ca5ca186d094c83d49d44d5754f28d88f75c533c3b62a50faf92990a082a715f23c828105b9448c4dc5aa0523f9b9846e04bfe8da595f184f616627f570541ee66d7e6d1756516b25b9c54803e9b4c7aa78147c912db1230349cfb98dc079bcaebca93739dae764502bcb91a520add472f69049db5b34d3fdde454590f1d9180124539548e40c8a460ec1a5afce15ea81c458e9bb440eebe178b0638bfa37c733b7650dfad3ac05c84530d97e8f3111a7a198c606891d0e87c5a3663864d1aff0ce7cb5e2d46bd82bab9636334584687bb8babe491e7129b8db2aa37424c880c5fd99ceaca2a08f39025c17574f1981122747e27aa6e585b25a0809d773a962b84e7c45021bea31f9593499dcc62c5f11c5a29c27598287ae1d3ea6c281996cb60fdfaeded028d67408513f34fa8a908ffa964001949b2a54a1c0165ab244f8f519a4a8daff911eaf9d8384583ad1a118636257dfb89b76472f39643d90ce9966569eb0bb99f3d52b5ab0abfe08210530d058ec837f1b767620e4e3307053c8637c3027dd839f55d67d6dd916d42ffd1c1d760e3355ba1f8e14748a5844c0785b18f226bbcebf905d8315451ad2d34506cc81ad97a1c16f38e05c76a10d184105ed77256d910cb0673875de2824574d46f1008391b3a4515bdc3c697ddcaa67282b657539738431872970a86a58e53fd7487563b865fc3146eaf796f5232ce6e00d6bc7ddbc6e11bac46c41510edc0393baeef33b32c81eabd7b9e5d270a3ad65ed770f8805bd38899afc63956130ba5678a38efbf1cd865aef90d6caebf721a0381a7fb5700e1a7377b8e93d439f146e27fff128e998f3c59eacb378dbb3cdcd38c0d184263a5134688aafb4b9076f3245cf9fddb922beda82a07b4e603571a28d7bc6bb897ddf257edc26fa49f743f5bb0299a6b7ac3f3a689cf38fe134ba0126732fb7443e0f59f5c36cc4c3c19c1847b107da07546895eca8005cf25a6413035d12253271472faa9e487df9b5d5632a85fa7071145db6c693b2651364b1973e2f28f69343e6cbd9b2e3b2f865a107db1bdf455e7724c4d7ccaf2763c53a13131f12260eb5394db25dfa1ce78dce68d39c2c3ef5a46fc377b4fd2cfcd89511c0cf1375a57ff54897cd0ea818bb4a50df3732f46d90de9ef69d0f6d2db4a91565fb3e38b1a36ec44c1350e9ecf6d06cbd8576f426013e27ab5f61672f5d71e94e5f272f9d45fdcf34a7ecb7f73d067b6630495abba0e9878037b61d1b7022968ef39b13fbb3106aa8cb4569feab21a82999851008d0ac7ec7b331f843d25ed5c845075cbca840f79bc2d7777e86e4cd5d78c34397f91f48f9720cdf0b305244af6eea96b09bb9edf9c15353c7c3ce3b8531aa037a94a0387176922e8d5b9ab4c9eff0588dd4cf1b9d9f70738fc2f07ac67958aa4190b71f3d96a78a2a9138ede712840bd2ee7a26e07d82a6ccf2dd56224c3235470e3f660091d5885e97e32420e32b2a0f5006970d208ae341840820f392f19f404b8e8d3ba14bc922b574da706dea3583263c900fe1b988fa379caf67b5912c6b60500d25550f00f6e95dbff42c893571532e4db1a22a168e0bff448c1627fc3558721e2743214c87736812ddc7fd7c1663724af17e1523f0cbed929e8ed74a5f62b0083785e7c9a3ff7813fe45f233bf1b3786878767c1ded867785c1a44e0ba404b52cbafc079cd034ace764d5f9814bebf1bbe38453f324d0464b60a1cfc6596f8dd3217aeda6c7f7bf63e906c651c129f62e0aafb89fc5d9c26218d4f4e3077a7c84b3d1d2dc5d205e7e742c42690894b87a7f62137188e49510045dab8eea5fcf699d486c7f3344eded36f63ded562ece7039473ccb450dd55fb45f733e5afc642a3335e5b2497756352d6f2014ddd7811090d2746c99d83d657e08cb1a237436b6267175294af2805ea4176ecb2bedbda54359c972f19e2e8bf41a4e06ffd884533f75ae676789fa702c0d5a185f122f0c1a9f7601a194cc708b1e4b4062a98bf82208b87dd563e9d2997da5fef2c6b5bc2298a5299429106b10c7ae9d8f1e0482708702292a23698971d334e10206d92574b4356c8630bfa83dcd8ef4d76426f1dfa4c2bf7602c0cf2afd42f1b896050f3e0ea32d4d914811b68d209cd15c36dd20cbbc40ff7583486098d76003550767ee1577c5a85b80065dd7dcf43126467f87664d6cdc106104cff7f9465cade2a22af524947bdec2ea25c49989609e21966af20da8a5a8edb8d5545c895bf10fde73d8e18c49929002ab3c4626d53bd2accdaf63429f80d2a4591205e4398b24c1f50e3fba0ecafb783c2050a30a26b8c82fc4d16354fa3ff526124e98efa6063d7ac3ead79fee039104d761a06214a2a60171af652c7c6c527e5670c281b47078e1870222a6e4c695065a8b4be1485bc6dd7189c9dd4168a38b7f0913ec782cec90b0d041500e1d16715a2415654fb16a5cdf4a9ceabcc038c56c696cc915864851e64de9b9335244bff4c1ff97a7e0cd2179faebd19b1d8a7d372567a9f192dca70e5b200af12602a46d381ecfbca185ea87ce87c115334f74f7d9c47e008785c9275026ca00d1df8438d749b864be341a7b86f32eb6a92c00880990754cc1c34482a145b2b744e81444b939c9db0eccdafd33edc4348622d9b5be461339e7d397f7f831649eaab4b32cd2f813c38872342ea22a14cf7a58b064600322fbefc63f0bbf9471823765be6226388fcbff0fc9f3d54ff53a6def2d78576f3ff78b5dbefb9929a78aad4623ac7c7f0f514fb11ffb145e32b61d739f95d65fa00217e103054c73cb66ee9608e793f470c17f06f81d90a4d0f3202e04ba95b1005456927e77fba95b7cbd9e9acc5f979452d66ab5926c27ae7245079948bb34c4d763dd416da1c9a6bf4e0dded61aed75ec1b1af679ff1dc3bc193466446077ac059a4fc2fbbc01f9a8d76c6ea2ad9671fb78024ac6a52d46bd432064b6e4ba1f514f214889fe28493483082cc8cc76a2f7b4026604a60ed563cc48a940e4c3e18f5e2977d7fb508753b1aca8c450f58a56b5510dc545739cb151e6842ae1ce14a57b12f47cae71607f5da4f8971805f194518793e636717bce083574471bb63234194ecbcbfb75be6288cbfa842a3751345246efb286541ec94b9e8b8ee1e18e0b0209f4137f2345a0aa68ddf9adfb55360854605868137208dd7b01613386a8a9a34e38bafe7d2071daf4e9429350a49c1f6bf4f152fe71cb575e94abf74395ce930246950c65564eaf5b8c6bd10f53c1857134c9f3bd7445a3e23f607310a683f44c78dcb9132eff74a8fbe6c1817ac7b2c9ee4c51c22c6334aabbdd6d6314f89b78df832691382926e2735280b5583fde84383c78528af8c023382e08940c7a4d3ba1dbe909b9a3f7c7865f715ef2ec10eb914a627468815daca92e5cf5fa3f1989c320f04e5a9c11aa67471023e536155b2dab7ec65ce8452b325e45adfd4dac906d6caf111667241a68c6f1fc3b9b9c64b280e168d1377288d716e11545af9145e775676b05327bd7d4e35a4ed6cf0bcc6988a8a98958f03d3436bd09ec98d0cda8820e8ed4cd9b08dab4ca04ff05800989b0211fdbf6be25b72431ddb3302b86f7899e7d63e24a4436022b642e0ea7e5ca0864f6a86c7948493eb4aa13d75769e818a53e61b009db4e1fe7a9793e39fc3bc958acb0d400f9203fd88f5955cf0e1fbcaec0159bf5394e32b677545da2e1ec3835fcd21f6c4c3477803ecc90736b807082477b89b12520f5de4e5a10535ec735a9318b1457f646e64290218825c1961adf80870ead71dc93e04cdce935064ce5d12cac3692f8dc10155a2a2da0b2a95fa6085d1ffdf9c6686f371f36c8d2f72f71f0a09ed02be7f9c95a0fa8a41edcef4532ef3f9bb010b5818cf6d76c43b291e59bad1f42a7ebd80937ac8212415a4e8fae56df56a66f7ef89297f63d61fbd24344a8fc8ae8aaa8d3d7bf3c377aa4222ecd7494367cd7edb9a87f52350d9744c29481cca3244d9ac0c6403d386cef47b07e44173b6fe3bd9232df5d96b7e3517ae8835fe92164bb924f21d0d0f436b1f57ed883b3d9bfdf8a62013efbed780d774cfafc1d50f07f35adf871fd0fc632c51f591775434fb2a509a2061cfb67a95da6bce1f0eaa7f550aad647d68f4275eecaba9ed99f7441af00862f84961672434f784122224c9f38ab01e4b3f378c3f08c8d4d0166d549e8a5d17e554b2e1c5c9a207ff0f2dc1c8174f3a26e7b7728b8eca1e6b044ebc088c5cac59880e549d344b610b8449d73dcd83ebcd693565546243ba46c80830c02382df9c9aa46b416965ce8d5f89ab43310cd017055c82dc7fdab24106b8d9d97e1cebf161fc6718be65ca5e52f4e3f695a404bac86dac7e0ae55e3691b919d7979a8d1f42edb13d3820facff5e80e1870283cf3369bb2dde5a1d42d4eba7fee7ce9509c9acc23e4ecf8a20030d612e03acc07a24a8c3152c05cc48870f286fb186fb9ac9ffecad20f6fe4e63905fc693fe48bac207525e20513c4ee83a5bb648768f168e357675800ff3bbe8e0998cd093d89ae6fdb04d65e83298ceb0cb605bb66a3fa00d88a343d1500c25f10acde5ba65336f95a5a680b5d6145420c68cc991cde5b37846403d605392b8eb8d8de87562187a1eb3cbe0812537675ed34f8c4d0dd577d0df8099dfc1e9a81d30c3034da3c335bc03564daaf8012884d1869f8b2eb811924798288633f9f3d003969e10ee04ef037d1793cbba5daf16555ba2413f13905c8ca98230a4219655618649b4148a00922f865f62c265f996573d09e7f9a8d448ffa43a1797e85f5bcfda48e583e93a68a24692ddf52edc1e4acd76c760b12033a7ef3f1df8a363dd8eecabd303557b6525965ac75aafe250bdeb7adffc044ed8db5be213bad78810fbcda578164cfa9507ef935a2db39366dcd3e7934b7953b178300cddd881015c1d3c61fea1a4b3af416e6ed2761a81b88a578e600b788f88cd775262ddf6b54cfb1c76ee024c1b231e3ae03bed4cfe5154865e102f10ca06ed249a6cf5534b7d7387031dca5b8ed057bdcd96def325de7bac61382d8e907fda3275e0ba5a9e4ee8aaa3672b5baf2c1d873ee2108289ba24e3c87c6b645bf8f70280d2d75c64b9e82e341d772e101a47d68c1e3177026717731824c501175da60a19e7f2c03b5d0d25d3b9a9316929e2dc35e94de7acf40e0aa840b4d50bac413f19eadc60c96acdea4bd8572c7f03c71fd8b83e7f19142f28a1cd93173ae68d1566e3f3c3d98e67912a1d1fbec4d19f852a6f2531288d7d7457b7477f80a6aeb1f6c9c8aea9d726f2fa736187a564b529e6514e60d84b53cdf713d1a10e80ca02d6f2300409b32162c04f8f430accc24e684d1c61da64f37228625eb76e466acb852679c884b2e31e3ddcee5c0e544cf66137c8a8e8db2275b96e2df5b15638421f67d3aa6e66c87c46d8e7a44ef3f4fba9372e93969a33f18a742aa9fe292d19fdbf5b5ddb576b3a256491db28f5d7f48c1a71e721fe99c4f82c9a1c763ef8b0021f55d3ffebbdc4ab148a29c0be7c97501f64eb64c84aeb20e048d828954799bafc00fe60e995c48d4d4775b1f8e1b536bfea568eab0d6e5c2ae8418822f01870b221d6dff7831fcb8c84e0bd9d150afc8b18b87d3036cc37db6b216d38521ab626016b120a4897cc6f2bcd16424ab5fff0b641d706769a4dc224b02fffe708e687a690e6cc17b445e5b671e4db8113bccd6880731c2ee3c50e67abe88e72f4109c13af4c7d2ddbe4a220006b3a9cc6d5eca29f776809c044f690bd2f250a9c286a966a0b38a719531b7ea16f8f7a9215402567df44b188a5da85c413ef057d1012dd7aac4b6e744305135db87892c271b2bca8165e06f6830c5a9d5e26cc2eb707af524836302ae74af59dda36471795c9b71659117c09a49557d76015d64029dfc3998a2bb94e15be4634298460691d50c64e6eaa97656b2db2993c325520462a47c6e1d53963c9310728383b5d2770fe0dfba9606dea8baeb5f329bf9f07e64864beb0d8b954b24317f8ac91606f9b9a0fec654cfbed96ea922221a2830a77cfa0eb5449593d895a9dccec0f03d10582d074b42a3d439b04b5f6adbf97a1b2d402931551f12c957c2cfc15a6a38f43fa1c1f37ed4dc196cbed9f1042681a8c83cffa22d2763cbbdcbe413711a4f3749c163b77587073393fc845ee53ae81c6eeb8958709318bfbaf86a70b7da2dfbb2e90fec2d6b8257ddc98037b8023d11eacdcf37c62699ad8d8e726f96ac00b10b8c35b53b5d990e156420874446630fa389d510a62429286b9318c74a4446f0d47ee22cd8227cb9da30af8424262fc9f091efe9398b29da66d786e988150133d7f5624f3a7a304122fa5dae2ae3a3b781413dafbaae94bda9bad1db36461b973a12bbb059428c76806ebabc30c94815ec6df31fa15a1beb1978e5be167317654ac24495384ccd574351dc149e4c111efa8877e925bf149d08c52c192744ac359a25429e82babbab5ac765138fcb690f465dc740212c63c89854d60c7de35e7b4c17d029c53b8e4a0032e078c328c3d02da28e0bea984a4d01fb31add560b93172c2a92f112ccbf9fe249783db876cff9468256ca73fb836eaad8f8aea853f077f279b437b1fab492804ed0829cf3320558ad6f16619ac2b103921309bda44cc5c1802969e9c561c5db000618b2a904e46ea765730f5cb7de7c00f4e6c47ebdb47db2e8a2f2f4c96739c7486facfe6f79a70a51f7039415765e4bcb7f3e3bd9ef96a7318cca6158912124bb0f7f44cf0b8c0cead055227550bfa0da1ce86708705046c2f3846338c6c2706bf92b4de6c22d447869d001b14fa13330d53a3c5a16d7bf888da75c89cb5f60f7783fbb0ccb3d4b1db48baac7b6aee2c3a75399dd966012c81d6df7c9805462a63555d7b067e45256a86db3adab167121fb9b4d6a063e526bf7cee7c4947656c5b9d9282b2a1577f011f94ff21992e44b934e38ddcde501a3c178c981ad3c7d2f5184ebbc28e8496cedb167842bbd9f5ef7ec95c41d0aae35fd6b796a8cf9363b57b3c59b9218c0d4bd5964d24fbb044b3fd5df6759fd31022c5375ece5e0e7603b6c9d17e5c07f13764302eee6ce14aed1a8f5268673c2b96551a70db5fc6386bbc42f069bdcaa3b55bccd3443c9a47843559e5910dc5a79492d700dff622c6924b5cd685ee00891014f70ac489ee1ce515211cc33b649b26866c4ec2a82a10e34854fb417076844fb32d633ca1d5dd8f95683c30dacd24c17148ec7749b499d16592843942afb18ab925d6fd094c1b1fc82477bcaa973ccc112a344a8af5e8311620de4ccbad136d657b754350a6bbcafa473642cdb2567ed064cdf4315637624d4a7a606201e0941eceae2e9e8efa05a6423f6f709dc9b6fa2409c7d7d233723d8d56cb593447e6b5b3bed3f2d567b564c6aede61daa840090c2f4a00b365016b44e06f21eb1b14c7285482990664b5b2b7e417e6874a4346e2b1410059efb90e3c48ee5c66f5e189b5e8dbd0e52c5c9b23c7cb7c3465f102223696ba5969db18f7609f0f9f50a9a9cb03bd01f0e68db139d82a74b4fb48c19c6301a49f6e043e653a226600fcb9b473e5737e9f0580fcffa5b809b541aa6055512b1216e2b3ccb35873e10f9746ffab3020bc0490b5297bbb5613eab1f8028cddbb9482a5aaaa4fd11f8d93fd213b8799da262fc0a2f64690a30c08cd4acdbd2c59945f433d39a61ca7cb019b2ed71827a14d29df9624e5c3f9d0053eb8a1578638fa18559fc2a925dd55157cc397e79478f7989934dcdfa2fc3ca5415377bc99733414fb633be58021058803c5d2f4bf75adcfcf67f3131551f81fa4a45373db6356cbb7dd71d3d4403153e28bbd94c9011a909adcd1dde03a44de50b039ac65d59b55f9a0883c021f7b12d228d4e44cac0123a9c7d4f9126535764b5991cadc8e2b5ece705523711b7ad4ecbc2593fb3bb42ab31b2d2e0c0c85c7a546933880506b2740fa37baa810a5cd1c7e798b663a980f308422d65e3f2f01fd46c919f16e2f447f4b942d650707c451230f655ef467c5cc923208f7bf8df6da760f66dffce7e357ba2f45c4266ff8997b70aa87b9d75d45fd6a7e31637089ad6239f123151f2126f3b042d00aec0dc937d731f69b3954e1b6b69ebac273d842c704b737f91eb15ae65dd73978ab7517c3d1392b040516505cc359e6c98bad9c76043175ab8d6233b1419ada7dcc63ca8e74d345bd67395bc2512f722482585ec58ad38cd0b3483dea0177b8b4df6d819618438540c464719b2aafe311f280e4bf639845d21d746a7c9845ebdb297b2411d2665c434f35b264c131054384c8b922584fa6aeb85cc55468f9716b51400efe8caa7a166e96e636f9987d290cb093bc30516db088ec201de33ff77ca5087c0e91a62095457168adc1b8d3ec0972b3bc633902bb8cb285bba4cb8e9a3d0fe098e2a58b55905bd07285df4eab45b20865ac91f368d31d81ab7ae977b00c3ccfd0d8de2563958cabac02e2b6ee3645c4eb131ba743fe61407ee32fb94ceda3b1898b6d75cb9772c52629878953c9b3362ad7526c76443d6f9ba62b46b9cb290e59cd948793df958b4c2bc3c9331eeb91f066bfe8a7b577d042a3f26d25702c9e59e7b4145353b9c24cf0c651c7c8bf15e5268b7952b2e1799e0d046c15d348e13834f8a4c9289a5da19c03bc9025294117159f8debf6c67e55baea2c20a37c15c2c6e0cb968616a55db4df2da2897bfc4fd86b85af7a2c7316c54489528d6b8f90da74d83079eb75d985f4e19b9cc3b9f0d30a1dc85550022c0397f10f8bc5047af8c9b3740429c52f178fec0a2796aee9bfeca659011b445515e355db803d9f30eadc47a748f30120801b2b6fadac79fc727b21105d396de3b9ab509f2eca027b443bf7b00197755eaa8f4e3f3480c7bc1aab059d1ff5293dd914676ece6cc42ca968bb6c17ef09208869a571bbee98d41aae777551a088e018c16bd3d9cd3ab341c91f76517c468394431c8f1747c48e3a9db66051481ce6b710fb13bff9ca583a31d507a2db16ae1024a3515ed4d6cab3f26e53a54f33e1e40908c43f019b14a55c52eacf9e9c59a4f337c0b1abf28e694c5077052035664a2248530c4a904a182c58bf30ef832eeb88732bc7ce747cd8eb2f47288d26d8521c203dc341be66fd8bbd366d8ac6c97c956b370f5a74eefbbb11b9fc974d4a5f3d1a0efa1601733929526854fbbf1bf8648c2d682f7f338a9155f80c850e3e445994a0ac71c6dbc5b6b5ce2a71d8d41c0dd39884dbc330c617ed17ca1e545fcf66b081e67ff4e423214e5a6dceee52123b63e1f2a6b915573548a9b2ff801a85213e511fb43dc4ee99467777600fc13d42367009586df06463df612f73e5096a0bd8a9584d49d21e3077f2c439a8811bf85c68a3a037d1e1127747415be16e5130333d7a0d86a74e8e804d4ed150448051940b880d5f568244f98174599da85174df3f96b40d0a1a97b2cf50678251688cd750d08a250399f9a6f32b57df8add79f3bf049c9a324f599fcf468da70613c18115c808c6781796dcf0ddbe9e5bf4a8da2944052ae959547f11c3a4f09dff44d5391069377e8799105b9f1b4260680397e2b9cbf3517128c949a8441855fbe338b5b02c129d1f29ba4240bf098190b3b2f14b9c72248bd1bda292deaefa4abbbca992dd64c81b6dfe6efc818e2301909461b44054528978557e90e46d8a32d7d50a576c3d1ef3553741bfe45049c53c3c804986bf1ba1a944889141fc2a612cb9f6bcae8760783ef1583a65ae8c8d83ad1513028c8f8f20bc4ecf10d517f19e227f13324127725822936336da705f9a34e225ad40ebfe43c80da2adb8f5ad491066a0f3d906c8d7a2b4d8b0203d43d745bd0dff4c53a48aa0bb8210b0e508afec0d03cfd29863a3008f1c9d6d6bf8b9b8af4d8418390fd89bebd7c17ba81acd479c54626f7a10cb8f4290a06114abdf27fc9c6c3c21059964cd8c9edbffc1f2f793cd6352065c3bf977d6ad27e77db945e16656e55e587b8cbaec44b1a384f453522e9e744f9ef46bcc301cf7e2ebac166f6095ef0c534b5844c21faeac23c26505aaa900b0b53fbcb8acd78a490ef643569f9c41eac3876bbc80bd6661f71422bc6f72fcae7f16c7dc9a3b980db20ed7a3de81fd88e257f4b37c9d6e27fc8c7a69a165732cd2e19932d3c8da9b08eb2ef43276355b452ece977fb8ec69c694626b961b8469507c09da03ac5e60dc907e6692e2c6dc757a0cd0b25297290caa2d29999f54570fe0328393d905727c2e65cbd931cbfc9c16c89e3e9ed1637b96bafcda8cf434667f2804e820e019366542cd5ddea9d72bca3e27eba50915668a64b1d9fd8352e0992f4a25a2574c0ec15715c3fa3a33720af81f97bf18242d0f87f214089a9fb28589faa3a6e7a880168f1e4aada47768137d64894509bf5171be131cad9b1d9ad33d2b774a47b250186d76536db939170e86a42e1c22042ad6f0fc34327323f2e870ef840f89ab6322c1ff70427e280b692b9d98f75b6c4148aa9a4f31208174eaa44110919845347daca7783c944b1db380cff20362d9566ed393c00d4c7abd8696cdab21a1c5fa4c646599125c55443122e9bc192508b138498bd3acd645cd970a2a552a360075242e3deb8da4578b4550b9888fff07842b24e03061b06301e75d4fa72101d22c28316cd7b13b85d58ce82fc2fd5ba66213b5f43bed3ec1248c675851ff736c17d8b3a53fb58e5633e77d14786ccf087db821b4afdc51512a05df983dd894d38a31b760094cf4aedf5c1f63a20a29f486183fc7735778dbc7593331033aa1138cb83cba3e9d91fb615bfd7c45b92e915b68bfa781b84fcec4f2d7f9a05ca706a08501b259da4e1f6c54abe60007cc586c992de11a1f02e4354a4e6237cd0080f56f847732bcce2e898cf0560d6ca422dba16b9b8fbe3f9734ad5496289b5f53980150a15ebbc6d36389e17a4444613f91514681a98de9782346c7956654c972988ec0b977600d1b431824718c617755a616ebee857a38420eb2d925d0b726660067bb309005c29c510143c2a6ed50579de2422f934dcf30b8bedeb8bef1c30bbc70a4c2e5b370abccb7053ef18f04a277084480261f7056bd72cf126e8ac280de3ad6d25b3ddfc4180383e34b239585a4f0511d72097fc5622b19d929e1ee20e5b5961ef06f1432475eb086644f0e8501c331f798ac0fd6c7c549c6022296d732df2101e86bd9a75f3bb54a9af55aa708ff9a6488115663811d9b12c67a48970d82ddf520e2e571496f32f24d577fa529ce020bb892502c9b15329466e7bd5494666147fc3d092ee3a1d09b3ddc5323ff0197cf76dcd3e8b89df22f6773837cd34a5621d98da5eec6770ce4e2f4bae1d7158111d287b811f9a8030dc94dd9085ff2cd623e1972f98ff876b8277dc928f9319b410f3be08124f20dd31bf396ba8cd5cd5322cd17024dd7aefc58cf1a1f8e7448b8031078f96f3ab4f6616eba0c1c451e6379607afa18fe7f3e829223b0cefc097e64ea8f32ec18b6d7f92871da485487b92da8ef10999daaefc43230f769f71a8491cea9d70a8cad95401b6aafd07943b4a29be16ea27780d66978ec61fb67018f9b5418a78e72b645a326cbf6e92d64c3137e91ce5e65337b31a95b9979c5eb759971c4f02a0b4e4eda71b55c75dc55657efd5ed0f3664419789c7c5cdc6249bc3c3b631385b03423d7d961c6aa97d461f74c15a59421adec8cc32b2daa131437d438e1ec93a3c75261712b19112c1f2b5cf9cef0f31c569f4c1f77b263c0a55328c349b9ca4fc62e4efcff06a767acbd69c9d9e160258df7d4ee84b5ea28fef45eccbd91178c3d42ce8a5dbe8dcd6b06839a696e2a73c9e4131da0744a183756372d18cc1feaba5c437c8b74b9209d88db713f689fc4861e767131ca3e633dbae970a19850a5da30014145b958042371580ae9de3b66f0c0b575997d0d8c46b1bbfeb132d2b99ca9ba79ea812b25f59774b15ba6257fd2b1dd5e5b258af9e603e60d88571eab34690ebf8ca23758413e1d519bdd32476d72dc6891fa632aef0fb408e5d0b59baab05e920fbaa419db57c4ff32a2f80a9bf500e57f7d22a2018abacc07bde9f4e13770056e94740131cbc2eb40505641462ce5257de69fb6c7f643421cb3ebbbe8bf2d60c07692bf89171e271078fd6ca2bf2260d0c4dbab5bffd7633d6ae0df4ecccdd2a1dde52cb14156746b8b9025c57fbfc786c4d1c64c6931ff4dfd7f5970c3c51de095a9dbbdbfa0fbf8fbd52ca2080d94fb5844b4806aa94ff225ce4efa9ed5e40ed631307529ad020a7b3e8a2d36f7666db149783ddd1b45c6e3d230826a266cb846660c74dda6f3848e2682155033ecaec6abf262e8a140462be94cae4807456ecd81455c1b28a4d3dce9f225b6c27ea4f94d56affb3f918c51d955cd182faefeb1d082dfb350d0ce0707290c8278ae9e7f19a09fef7e4d784fc8d34b775b49cfc02348eebcf9f9190f35e6f89924d9169a62f1d485ad8807ebbc9e5d98089e10d7035c4383da895f34a5f6c7d5f8126768b327d90fe9368ce60d3e6f8d42a5c265ddb1dee49b0f3b803e84bb2b45c471c97be50ec6bfe64c3af0c7780fad6edc4e2b53e7d08ff21f7c337d3877253e2dbad0af1502c27255311b7a81fda684541afeba19a2a551b4424957459c6f4d87c8c90603618f62fe4cac5f2833c6d3179579d55147b2e0b0f0899693ca24fc4eaf0d58b042c297b1c1f4b21e942d5ce921455f5b7f8378dd427b0fcca912eb98a4cf1e1b6dc25f4e5ffb56275d694417f5de2a21281c122a9b36e355885274e785aa6191ed23687c8621c3d566864b2b5a35a56dd3aaad33c556feb94224c0b933201392d78311d4540753f1e8973802acda01e4a69b022188f43546586348a8f5b5ba3111fd17205a93d383890a61b6750daeb1b571b4957f2455836136cf4de39583a3f103736cd97df9fe05ded46fa7e953438a382a46f87a01aa9eb07a11950e3305fcb67f21aebbdfcd85995f3250d7cf7871b397ad1e971c2fbd01a853d3886d0ed77e24a60c2d9e9d5611a3735a3b97de8d3500aa89e2f2547b075ce2ab58b3b5a08c2602c8ea1625531f8ea4e18d5442175771731ada96857362ed23d4473014430d7aeac329551cbbfdc0a8577edf78b96f69e3d87630e6d0a24f3bc6b0d81c00ed61ca57c39b10cd44f69f440cf8d6c29b0497551fff6d0ed8462bb240c4332093dea0947d74125591178e50ac2eb3805e3d2b35cacb60a5d3c932d0deb7480682ca91e29acd943dad6c2ef932325cd9a55b3ed8146323075f9454c565c2af3873e83ae8939602c3e6435f2cf3deb682a937ec4083ce7efb5f328156d5ffb97120ad047ee817c1cc4fb54bec0ca72b60d0f75ce4dd12eea1137df4bd007fd8ce0d1959125108c7de333144317789e81b783a657b4f56d271568ed7946797ec9a52cf71218a61d6ade898177baf0ae539ca7c86ba5ddb9f2a4f33098cac6ef1f8335facdd8087575684b98cf59595c03959e682b76eac50dab33cc5bc3282bafed635e831b61c8039e74917a2c067717d4eb487b55d14bda8e2986b31869824d357dc900205b93269e5fa01018f4c87483e05dced4884ddccc19cbd228460aeb55b5362ea16bac03feebd2d88af44f6552e80210e471ccc1cccfcc77fb0bed8ed89ed4a691b037c3d48fc5eafb56f9c1707a5ed9fad0d22d6358a7a8602b39e12d48cd94fa0ffc32c875437aef483fce89af695192669d24da095fa8ae44dda5aedc0918a75cc3cc37897b91c49149f7c82577e1e23ab5942e7fb04739363622d2af430494a84b75baf958b62cd0f13d49e30f6148bb2675b506ac2e18cc75f0209f0263fdf7370fc663544e18ebc83021eb677c663ff0f55ba38139c4a6edcd8e2c1b3310a188f0435f57816eba0eac4864c332179bc411f7c83a41e8d3e352f54aa1098b3a574f7a42e61a81fcf119bd4a0a219d7af75e736827e1e8f2a6f5554037e944118a719c36eafc1baf227960f16dfcfa323f7f2dd8f667f045cbfb78abd3cd9e7b8a2befe09cb95e7416b02975a0b6938bd1bf2a5c4bf0355f035e35768f29a32c4d923798de8a94684ec0806617d1ff4298f723b31f1b642411444f47a61c478e9a995e228d9f7e1cc358e7986024d28d977dc9fd0f37108e713b367c70735e3ebbf5a30ae5c6a47a9f1c9d0ec05ad5c135c929a5f721e6e34eb2f97fc779f50fc391d040bfb824ab7ef2540c27b9d27c65f35e1fc26e6cfe0fc97721ab12411ede0da563f92093a730b3be7d4cbd16e34418bd905289df1bd578f46b4dfc2b7c56bff8f0ee7b2facc70ed5be91c3e6f5c9f548d9b5ccea495db244f7dbd317e938493b05b29926902bc9a461dc2b810dfb0f9b8df218626b3e7a028df6595729333a54e5b6052e7e7cfce6eccd664df282b4153b93e0b8b30dc4415bad37b2ef8e4996cfc5d18a0df6cf5686d6515aeff240fe36023b21c25d51a6d3a62d49ae128f78725c9b2ac1067c8f79318bc9c285befb4f3cd7bf64fc925a194919f1b9c1b407345eb49a7a51a10b6ce4aa199ffb85fd762cee0bb16241f6f847d5ae56b10120d71ca041fb5dd14b35f78caface6fe3e5bbf639f23b61a66092e6c1e19220e9327ef465b4f2f995abd9c5ce9e4fa1c6d2471f9cf6e890f66c76699053f2797f1b806ad66325a36e6c815a4860f3295988676dd7eda5a00ac5a4994870b86d11208271560cee738f7437c27bc476c2f24dff19e722324d9b055efb6b48dd798486c6cd3d117b566faa432400ea942a9a17bee49beedc7443c82f13013da1c0b267ab079bd370ae91eb1a63c7a1907cda4d6757c01842fe5b1f4acfd44d127b90d248c0ebb7d0ad1370e7413d0d97d88fbc2a113c703c420f356b43ee9464ea05f7adf7c3588d1a3e0aa05ba6a83b743604d414786ce16fb35bfaa7d942dbfdd7011f75cd9d7e400177cb77d4544ce72a9d2de65f27a61c5bf1f17523a2c579b4bd3ff187ce7dff3be9da6eb0a47bd3c58fc282284de5903a0f74f4be50c2dc7c7980828d47da868b067f5d6accbec0161fcb0e21ce98104f3298371571d5449cbe51cb42504e0084ca8374598c1133a1214ce3af976987af69af46742e4c8274581abf61e413587d53f4a6476a6ae6c9b138f8378df5fe070c56f9a4150262ed88e77d2791e84627375a1772da6719939f827d580c02598e8faa324ada9343c06d1eb53290774ad5f299ee74414ec783d7f6a7539ef7f9dc1a408d249ebe478939e9f600d3b26f7606832bd21b4b7a462f5ddcaade9eccfaf12b2749e4aec379c96194ae8c7d864fff763cdfa4835a15befd0a7074fee6396dc6f7cd02e5321f1108228edc4bb68d7c003e7c02d2f7bb53309736969e203885113a7f54f171e7878f7a01ff9cb886b63a68f0b7291f0a3169260c460bde4d92f40b1d44afadc50f2921d949dec4579f2dea73058543b2e934b30b68a6ded2f03e53623fd99abf497de320a17fe8fb5da80f7abbdc5871745f6d0f136c9ad64345d7c163ceff21ea74ce552ecd6d084816aebf21f2ec3ef0b566cdb695e087d18c291f1b28cdd32b39f3a2b15dc762c6b1d70ad836c95b0936404e6d64884460cf2709470a687d414bf7cec8240b1fe9718cce0f6bef547e44e0a287950fc1d86aa317f5cca275a649311e9854ba4962fdf0e3275a7d95958888483fce109fc78074698748d9d07b86ce7fbf26cf8c4af022b5dd68368cb5fa75e6e311270a7f1f99dc63950ad956bbe4da8d89b6a6c44fc1c186b1c3fb97e31e3c4c2ab9e10bff53c1244ffeca72926cd735545ac790f475a41db025ab0ad0f3f81fed68e4e3b949a9787c914237e147a8601ba0e81729dec21d40e173d4d8669d288a644827e9a2e0254861dd35274ab8c710eb960bd792a35a812722f8c132287050f8b832755670dfe1a3355f8d5cb983ee9f77c2f41d2003be30cac895928a99dc8fd3b8186e6510f47bfab5c3c0859e7599c7657521c8f1dc706f13d2b1b5132eeb60f78d56a777d9c11c2b88ab958883a7f540c9d953f01acccdcadafaaa241f6c78a4688cafc456d3add13858d7f6e9971a4409d3bc414fa54b17ceeabc416bc0686d568e06a388fc49b4b5f2c584ea6f09d4ecba063019f16c89507ed892082298612a4f47110c5698d2f03bf14d4e1935b2498febbb576e5da99e655936c1700db2579f4acd80c42f55cb11e83e2e93424e9a39cf2d870bfad96e41032ff316ff04b3cbbfeba321d3cf19afa3d17d22df8190f1cdbc4ab400f37cb3585f8aefdf42aeb6a01631e80156cc1b05f68292e6d26af6c5468e73b746ab7ecf9d6ebd71cc6c82e35ee17c5b6e4594eb93d348f59f1d182db3714afc8216326b176b3fe06ef003d5fb09a9f1d83da2e40bfdbfcd51d3a05f5a2e4d611cb4252edc9f7d4de3aeefbdf125b0665fb2d5c193aa29baa66e59471a58054c44592f9b7277ea7fa029a78641ead4a356c21099d5b802b11b1ee631dc67ad59d4ef4186af133e21daa23f4a4b14e9c0d5fcd13fc829473b6791341570b922ebe2671c8fabfc939f0f93fb67fbb400842be45b5fe7ef0230a8ffe8e428e71025fc31f67cc2afd00d6a0da1e67e717a9442e02511af1c1914202037f14242bc9d138fc4c03009bd10850e9caab94650a686cf491124a07e45d46dfcc763a41ac890b6e15d1506ffaf0d0bf8edf77afe6a4afb7ea75a35589b00eca0d1e32754c4b3c42c647db107d62e608ec476ba002d0fd5e2266d83f1312c00b0f0ead667149642d59ff71149ea2d0c077d18d091d6d91f63f704fcba8b4b787d4859405a5e0eb32b775c72be62a334498e11104455bffa4cc4c6590c5d0578af99ea9351853aaba906cc15daef434b20d4123b591679e9d82c3b209b9b0de3845b52c0ac709b62f1af87e9a7f6b789c49023608b5864503dd50b308a68fdd811d2afb3b08ef4d43f94923dee4263b8c4c7291268ab7fc0214b0231ea9e0baf6ea11edb033b90eb391256ce84c4f9182d2bc32aff9c87dd429f7aac3ee29063ba7c1f9e199148b002b61927bbb45d2ef3aad7f303a85bf7f5478d1e9cb707f65bd4580e748d8f11f5a8caecc80aec967a64983efecafc9f608cef644d6bdc0888d4e157c6cbc520049aecfbd2f912a56cd9a736ac6188c1e09c8280e1ee9abe899ff300b9397d2e6b2f2e7d45c240317abc8416470bda70c071661a83c99c59fd18c9f846c42571c4800514b6a667284ea9a57e32f187f14103c304ebf94d5e63ea1dee2277169505a01d97163add62c1dab9eab95b1785e3342dbbce42715b5f20cf28067088196718ddaea1d7231069a4cfe3cce925d0ca8cf67c2194234e538094206605c83bfc297c9eb2c57f4d8618d73822fd93f6c19255535c63eb8042cb239a87449b7506ea4fe0a6ef0ca349c476443708eee3e7f260ad94b9c2b8ec95e06bff76f0e985cea7552fa4621ac1cfd00ff76eb7832ec84c558dd8948db41dc6d4aab0af5554b90832c124a104472d385e873d0e96d5a26580984813c7ed6dca6848dfcb4edba6966d9b8d166b03d3cc61f8e8c04766b6c366186250c9d593c7d939600ac244225c1294331b7

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 800000 in
set_option maxHeartbeats 0 in
theorem not_prime_137 : ¬ (a 137).Prime := by
  exact composite_of_split (m := a 137) (hi := 3762) (lo := 3762) (r := prefix137)
    (by decide) (by decide) (by decide) (by decide)


/-- From 3 to 400, the only indices left by the kernel certificates are this list. -/
theorem not_prime_checked (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 400)
    (he : n ∉ [217, 221, 266, 282, 330, 334, 358, 397]) : ¬ (a n).Prime := by
  by_cases h57 : n = 57
  · subst n
    exact not_prime_57
  by_cases h106 : n = 106
  · subst n
    exact not_prime_106
  by_cases h118 : n = 118
  · subst n
    exact not_prime_118
  by_cases h137 : n = 137
  · subst n
    exact not_prime_137
  apply not_prime_bounded n hn hn'
  intro hm
  change n ∈ 57 :: 106 :: 118 :: 137 :: [217, 221, 266, 282, 330, 334, 358, 397] at hm
  simp only [List.mem_cons, h57, h106, h118, h137, false_or] at hm
  exact he (by simpa only [List.mem_cons] using hm)

/-- No term after `a 2 = 5` up to and including index 216 is prime. -/
theorem not_prime_initial (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 216) : ¬ (a n).Prime := by
  apply not_prime_checked n hn (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- No proper divisor was found for these indices in the second interval. -/
def extraMissing : List ℕ := [406, 430, 493, 498]

private def extraRowOK := rowOKWith 500 extraMissing

private def extraRows0 : List (ℕ × ℕ) := ([7, 5, 2, 2, 3, 0, 2, 2, 3, 7, 2, 2, 3, 3, 2, 2, 1223, 3, 2, 2] : List ℕ).zipIdx 401

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem extraRows0_ok : extraRows0.all extraRowOK = true := by decide +kernel

private def extraRows1 : List (ℕ × ℕ) := ([11, 3, 2, 2, 5, 7, 2, 2, 16871, 0, 2, 2, 911, 23, 2, 2, 23, 5, 2, 2] : List ℕ).zipIdx 421

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem extraRows1_ok : extraRows1.all extraRowOK = true := by decide +kernel

private def extraRows2 : List (ℕ × ℕ) := ([3, 37, 2, 2, 3, 476059, 2, 2, 3, 3, 2, 2, 17, 3, 2, 2, 9769, 3, 2, 2] : List ℕ).zipIdx 441

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem extraRows2_ok : extraRows2.all extraRowOK = true := by decide +kernel

private def extraRows3 : List (ℕ × ℕ) := ([5, 563, 2, 2, 1753, 31, 2, 2, 7, 68507, 2, 2, 73, 5, 2, 2, 3, 23, 2, 2] : List ℕ).zipIdx 461

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem extraRows3_ok : extraRows3.all extraRowOK = true := by decide +kernel

private def extraRows4 : List (ℕ × ℕ) := ([3, 13, 2, 2, 3, 3, 2, 2, 79, 3, 2, 2, 0, 3, 2, 2, 19, 0, 2, 2] : List ℕ).zipIdx 481

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem extraRows4_ok : extraRows4.all extraRowOK = true := by decide +kernel

private def extraTable :=
  extraRows0 ++ extraRows1 ++ extraRows2 ++ extraRows3 ++ extraRows4

private theorem extraTableOK : extraTable.all extraRowOK = true := by
  simp [extraTable, List.all_append, extraRows0_ok, extraRows1_ok, extraRows2_ok,
    extraRows3_ok, extraRows4_ok]

set_option maxRecDepth 16384 in
private theorem extraTableIndices : extraTable.map Prod.snd = List.range' 401 100 := by decide

/-- A kernel-checked proper divisor for each of the 96 listed terms from 401 to 500. -/
theorem not_prime_extra (n : ℕ) (hn : 401 ≤ n) (hn' : n ≤ 500)
    (he : n ∉ extraMissing) : ¬ (a n).Prime := by
  have hmem : n ∈ extraTable.map Prod.snd := by
    rw [extraTableIndices, List.mem_range']
    exact ⟨n - 401, by omega, by omega⟩
  obtain ⟨⟨d, k⟩, hrow, hk⟩ := List.mem_map.mp hmem
  change k = n at hk
  subst k
  have hcheck := (List.all_eq_true (p := extraRowOK)).mp extraTableOK _ hrow
  simp only [extraRowOK, rowOKWith] at hcheck
  split_ifs at hcheck with hd
  · exact False.elim (he (of_decide_eq_true hcheck))
  obtain ⟨hd1, hdlt, _, hres, hsmall⟩ := of_decide_eq_true hcheck
  exact not_prime_of_proper_divisor_row (by omega) hn' hd1 hdlt hres hsmall

private theorem not_prime_of_large_factor {d n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 500)
    (hdone : 1 < d) (hdsize : d < (2 ^ 2 : ℕ)^((n - 1)^2))
    (hres : residue d n n = 0) : ¬ (a n).Prime := by
  have hdiv : d ∣ a n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_sum, ← residue_cast d n hhi, hres, Nat.cast_zero]
  have ht : (2 ^ 2 : ℕ)^((n - 1)^2) ≤ a n := by
    unfold a
    simpa only [show n - 2 + 1 = n - 1 by omega] using
      (single_le_sum (f := fun i => (i ^ 2) ^ ((n - i + 1)^2))
        (fun i _ => Nat.zero_le _) (mem_Icc.mpr ⟨by decide, hlo⟩ : 2 ∈ Icc 1 n))
  intro hp
  exact (Nat.ne_of_lt (hdsize.trans_le ht)) ((hp.dvd_iff_eq (by omega)).mp hdiv).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- The segmented proper-factor search found the divisor 6,328,815,457. -/
theorem not_prime_430 : ¬ (a 430).Prime := by
  apply not_prime_of_large_factor (d := 6328815457) (by decide) (by decide) (by decide)
  · exact (show 6328815457 < (2 ^ 2 : ℕ)^17 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  · decide +kernel


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- The segmented proper-factor search found the divisor 2,301,891,959. -/
theorem not_prime_498 : ¬ (a 498).Prime := by
  apply not_prime_of_large_factor (d := 2301891959) (by decide) (by decide) (by decide)
  · exact (show 2301891959 < (2 ^ 2 : ℕ)^17 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  · decide +kernel


end A113257Sieve

#print axioms A113257Sieve.not_prime_extra

#print axioms A113257Sieve.primeCount_isBigO_loglog
#print axioms A113257Sieve.squarefree_divisor_count_remainder
#print axioms A113257Sieve.not_prime_430
#print axioms A113257Sieve.not_prime_498
#print axioms A113257Sieve.primeCount_le_of_square_weights
#print axioms A113257Sieve.primeCount_le_selbergLevel
#print axioms A113257Sieve.primeCount_isBigO_log


#print axioms A113257Sieve.primeCount_le_selbergLevel_sharp
#print axioms A113257Sieve.primeCount_eventually_le_six_add
#print axioms A113257Sieve.primeCount_le_twenty_log

#print axioms A113257Sieve.primeCount_le_selbergLevel_moment
#print axioms A113257Sieve.primeCount_le_nine_log

#print axioms A113257Sieve.primeCount_le_seven_log

#print axioms A113257Sieve.prime_power_shift
#print axioms A113257Sieve.unique_prime_power_phase
#print axioms A113257Sieve.power_count
#print axioms A113257Sieve.modulus_count
#print axioms A113257Sieve.modulusPeriod_eq

#print axioms A113257Sieve.modulus_count_remainder

#print axioms A113257Sieve.shifted_count_remainder
#print axioms A113257Sieve.squarefree_interval_remainder
#print axioms A113257Sieve.primeIntervalCount_le_selbergLevel_moment
#print axioms A113257Sieve.primeIntervalCount_eventually_le_six_add
