import FormalConjectures.OEIS.«113257»
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals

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

private theorem primeCount_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N M : ℕ) (hM : ∀ p ∈ s, p < M) :
    primeCount N ≤ sieveCount s N + M := by
  unfold primeCount sieveCount
  have hsub : (range N).filter (fun n => (a n).Prime) ⊆ (range N).filter (passes s) ∪ range M := by
    intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    simp only [mem_union, mem_filter, mem_range] at hn ⊢
    by_cases hm : n < M
    · exact Or.inr hm
    · refine Or.inl ⟨hn, fun p hps hdvd => ?_⟩
      rcases hp.eq_one_or_self_of_dvd p hdvd with h | h
      · exact (hs p hps).ne_one h
      · exact hm ((index_le_value n).trans_lt (h ▸ hM p hps))
  have hc := Finset.card_union_le ((range N).filter (passes s)) (range M)
  rw [card_range] at hc
  exact (card_le_card hsub).trans hc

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

private theorem residue_cast (p n : ℕ) (hn : n ≤ 400) (k : ℕ) :
    (residue p n k : ZMod p) = ∑ j ∈ range k, ((j + 1 : ℕ) : ZMod p) ^ (2 * (n - j)^2) := by
  induction k with
  | zero => simp [residue]
  | succ k ih =>
    have hexp : 2 * (n - k)^2 < 16^5 := calc
      2 * (n - k)^2 ≤ 2 * 400^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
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

private def rowOK : ℕ × ℕ → Bool
  | (d, n) => if d = 0 then decide (n ∈ missing) else
      decide (1 < d ∧ d ≤ 11813441 ∧ n ≤ 400 ∧ residue d n n = 0 ∧ (5 ≤ n ∨ d = 2))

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

/-- Every index from 3 to 400 outside `missing` has a kernel-verified proper divisor. -/
theorem not_prime_bounded (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 400) (he : n ∉ missing) : ¬ (a n).Prime := by
  have hmem : n ∈ table.map Prod.snd := by
    rw [tableIndices, List.mem_range']
    exact ⟨n - 3, by omega, by omega⟩
  obtain ⟨⟨d, k⟩, hrow, hk⟩ := List.mem_map.mp hmem
  change k = n at hk
  subst k
  have hcheck := checked_row _ hrow
  simp only [rowOK] at hcheck
  split_ifs at hcheck with hd
  · exact False.elim (he (of_decide_eq_true hcheck))
  obtain ⟨hd1, hdlt, _, hres, hsmall⟩ := of_decide_eq_true hcheck
  have hdvd : d ∣ a n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [cast_sum, ← residue_cast d n hn', hres, Nat.cast_zero]
  have hlt : d < a n := by
    rcases hsmall with hl | rfl
    · exact hdlt.trans_lt (large_value n hl)
    · by_cases hh : 5 ≤ n
      · exact hdlt.trans_lt (large_value n hh)
      · interval_cases n <;> simp [OeisA113257.a_3, OeisA113257.a_4]
  intro hp
  exact (Nat.ne_of_lt hlt) ((hp.dvd_iff_eq (by omega)).mp hdvd).symm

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


/-- From 3 to 400, the only indices left by the kernel certificates are this list. -/
theorem not_prime_checked (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 400)
    (he : n ∉ [118, 137, 217, 221, 266, 282, 330, 334, 358, 397]) : ¬ (a n).Prime := by
  by_cases h57 : n = 57
  · subst n
    exact not_prime_57
  · by_cases h106 : n = 106
    · subst n
      exact not_prime_106
    · apply not_prime_bounded n hn hn'
      intro hm
      change n ∈ 57 :: 106 :: [118, 137, 217, 221, 266, 282, 330, 334, 358, 397] at hm
      exact (List.mem_cons.mp hm).elim h57 (fun ht => (List.mem_cons.mp ht).elim h106 he)

end A113257Sieve
