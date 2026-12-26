import OMAReductions.R_OeisA38771_conjecture1_R1

-- Credit: @kumagi
/-!
Source: https://oeis.org/A038771, Greathouse and Ordowski, 24 April 2015.

S counts primes in the translated interval, with offsets starting at 2.
Removing the prime pairs leaves a nonnegative difference D. Its j-th
binomial moment counts j-element selections of distinct remaining shifts
over the block [N, 2N]. Even and odd Bonferroni sums give opposite bounds
on the number of indices missed by all the shifts. The truncation order
may depend on the block. No distribution assumption is made in this step.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R2
open Filter Finset

/-- A first moment surplus over prime pairs on arbitrarily late blocks. -/
def H1 : Prop :=
  let S (t : ℝ) (n : ℕ) := (Icc 2 ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊).filter
    (fun c => ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime)
  let D (t : ℝ) (n : ℕ) := (S t n).card - ((S t n).filter Nat.Prime).card
  ∀ t : ℝ, 1 < t → ∃ᶠ N : ℕ in atTop, 0 < ∑ n ∈ Icc N (2 * N), D t n

/-- Eventual upper sieve estimate above 2. -/
def H2 : Prop :=
  let S (t : ℝ) (n : ℕ) := (Icc 2 ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊).filter
    (fun c => ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime)
  let D (t : ℝ) (n : ℕ) := (S t n).card - ((S t n).filter Nat.Prime).card
  let M (t : ℝ) (N j : ℕ) := ∑ n ∈ Icc N (2 * N), ((D t n).choose j : ℤ)
  ∀ t : ℝ, 2 < t → ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
    (∑ j ∈ range (2 * k + 1), (-1 : ℤ)^j * M t N j) < 1

/-- Recurrent lower sieve estimate below 2. -/
def H3 : Prop :=
  let S (t : ℝ) (n : ℕ) := (Icc 2 ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊).filter
    (fun c => ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime)
  let D (t : ℝ) (n : ℕ) := (S t n).card - ((S t n).filter Nat.Prime).card
  let M (t : ℝ) (N j : ℕ) := ∑ n ∈ Icc N (2 * N), ((D t n).choose j : ℤ)
  ∀ t : ℝ, t < 2 → ∃ᶠ N : ℕ in atTop, ∃ k : ℕ,
    0 < ∑ j ∈ range (2 * k + 1 + 1), (-1 : ℤ)^j * M t N j

theorem zero_row (m : ℕ) :
    (∑ j ∈ range (m + 1), (-1 : ℤ)^j * (Nat.choose 0 j : ℤ)) = 1 := by
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]

/-- The error of each positive row is a signed binomial coefficient. -/
theorem block_sieve (s : Finset ℕ) (d : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ range (m + 1), (-1 : ℤ)^j * ∑ n ∈ s, ((d n).choose j : ℤ)) =
      ((s.filter (fun n => d n = 0)).card : ℤ) +
      (-1 : ℤ)^m * ∑ n ∈ s, if d n = 0 then (0 : ℤ) else ((d n - 1).choose m : ℤ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcard : ((s.filter (fun n => d n = 0)).card : ℤ) =
      ∑ n ∈ s, if d n = 0 then (1 : ℤ) else 0 := by rw [← sum_filter]; simp
  rw [hcard, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  cases d n with
  | zero => simp [zero_row]
  | succ r => simp [Int.alternating_sum_range_choose_eq_choose]

theorem even_cover {s : Finset ℕ} {d : ℕ → ℕ} {k : ℕ}
    (h : (∑ j ∈ range (2 * k + 1), (-1 : ℤ)^j * ∑ n ∈ s, ((d n).choose j : ℤ)) < 1) :
    ∀ n ∈ s, 0 < d n := by
  rw [block_sieve, pow_mul, neg_one_sq, one_pow, one_mul] at h
  have e : 0 ≤ ∑ n ∈ s, if d n = 0 then (0 : ℤ) else ((d n - 1).choose (2*k) : ℤ) :=
    sum_nonneg fun _ _ => by split <;> simp
  intro n hn
  by_contra! bad
  have hp : 0 < (s.filter (fun i => d i = 0)).card :=
    card_pos.mpr ⟨n, mem_filter.mpr ⟨hn, by omega⟩⟩
  omega

theorem odd_gap {s : Finset ℕ} {d : ℕ → ℕ} {k : ℕ}
    (h : 0 < ∑ j ∈ range (2 * k + 1 + 1), (-1 : ℤ)^j * ∑ n ∈ s, ((d n).choose j : ℤ)) :
    ∃ n ∈ s, d n = 0 := by
  rw [block_sieve, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
  have e : 0 ≤ ∑ n ∈ s, if d n = 0 then (0 : ℤ) else ((d n - 1).choose (2*k+1) : ℤ) :=
    sum_nonneg fun _ _ => by split <;> simp
  have hp : 0 < (s.filter (fun i => d i = 0)).card := by omega
  obtain ⟨n, hn⟩ := card_pos.mp hp
  exact ⟨n, mem_filter.mp hn⟩

/-- The estimates are lossless if one takes enough moments on a finite block. -/
theorem full_sieve (s : Finset ℕ) (d : ℕ → ℕ) {m : ℕ} (hm : s.sup d ≤ m) :
    (∑ j ∈ range (m + 1), (-1 : ℤ)^j * ∑ n ∈ s, ((d n).choose j : ℤ)) =
      ((s.filter (fun n => d n = 0)).card : ℤ) := by
  rw [block_sieve]
  have hz : (∑ n ∈ s, if d n = 0 then (0 : ℤ) else ((d n - 1).choose m : ℤ)) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hdn : d n ≤ m := (Finset.le_sup (f := d) hn).trans hm
    split
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hz, mul_zero, add_zero]

/-- In the difference of the two counts, 0 and 1 are never counted,
and the least witness is attained by the nonempty-set theorem for A038771. -/
theorem hit_iff (t : ℝ) (n : ℕ) :
    let S := (Icc 2 ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊).filter
      (fun c => ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime)
    0 < S.card - (S.filter Nat.Prime).card ↔
      (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ)^2 ≤ t := by
  intro S
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let T := {c : ℕ | (c > 1 ∧ ¬ c.Prime) ∧ (Q + c).Prime}
  have ha : OeisA38771.a n ≠ 0 := OeisA38771.a_n_exists n
  have hex : T.Nonempty := by
    by_contra hn
    have hempty := Set.not_nonempty_iff_eq_empty.mp hn
    change sInf T ≠ 0 at ha
    simp [hempty] at ha
  have haT : OeisA38771.a n ∈ T := Nat.sInf_mem hex
  have hp : 0 < (Nat.nth Nat.Prime n : ℝ)^2 := by
    have := (Nat.prime_nth_prime n).pos
    positivity
  have hdiff : S.card - (S.filter Nat.Prime).card =
      (S.filter (fun c => ¬ c.Prime)).card := by
    have h := card_filter_add_card_filter_not (s := S) Nat.Prime
    omega
  rw [hdiff, card_pos, div_le_iff₀ hp, ← Nat.le_floor_iff' ha]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hc, hnp⟩ := mem_filter.mp hc
    obtain ⟨hi, hq⟩ := mem_filter.mp hc
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
    have hcT : c ∈ T := ⟨⟨hlo, hnp⟩, hq⟩
    exact (Nat.sInf_le hcT).trans hhi
  · intro h
    exact ⟨OeisA38771.a n, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨haT.1.1, h⟩, haT.2⟩, haT.1.2⟩⟩


theorem main : H1 → H2 → H3 → OMA.R_OeisA38771_conjecture1_R1.H2 := by
  intro first upper lower
  let S (t : ℝ) (n : ℕ) := (Icc 2 ⌊t * (Nat.nth Nat.Prime n : ℝ)^2⌋₊).filter
    (fun c => ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime)
  let D (t : ℝ) (n : ℕ) := (S t n).card - ((S t n).filter Nat.Prime).card
  let u (n : ℕ) := (OeisA38771.a n : ℝ) / (Nat.nth Nat.Prime n : ℝ)^2
  have hit (t : ℝ) (n : ℕ) : 0 < D t n ↔ u n ≤ t := hit_iff t n
  have eventual (t : ℝ) (ht : 2 < t) : ∀ᶠ n : ℕ in atTop, u n ≤ t := by
    filter_upwards [upper t ht] with n hn
    obtain ⟨k, h⟩ := hn
    exact (hit t n).mp (even_cover (d := D t) (s := Icc n (2*n)) (k := k) h n
      (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have bound : IsBoundedUnder (· ≤ ·) atTop u := ⟨3, eventual 3 (by norm_num)⟩
  have nonneg : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, show ∀ᶠ n : ℕ in atTop, u n ≥ 0 from Eventually.of_forall (fun n => by unfold u; positivity)⟩
  change liminf u atTop ≤ 1 ∧ limsup u atTop = 2
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [liminf_le_iff bound.isCoboundedUnder_ge nonneg]
    intro y hy
    let t := (1 + y) / 2
    have ht : 1 < t := by unfold t; linarith
    rw [frequently_atTop]
    intro a
    obtain ⟨N, hN, hsum⟩ := frequently_atTop.mp (first t ht) a
    obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ n ∈ Icc N (2*N), D t n) ≠ 0 from ne_of_gt hsum)
    exact ⟨n, hN.trans (mem_Icc.mp hn).1, ((hit t n).mp (Nat.pos_of_ne_zero hne)).trans_lt
      (by unfold t; linarith)⟩
  · rw [limsup_le_iff nonneg.isCoboundedUnder_le bound]
    intro y hy
    exact (eventual ((2+y)/2) (by linarith)).mono fun n hn => hn.trans_lt (by linarith)
  · rw [le_limsup_iff nonneg.isCoboundedUnder_le bound]
    intro y hy
    rw [frequently_atTop]
    intro a
    obtain ⟨N, hN, k, hk⟩ := frequently_atTop.mp (lower y hy) a
    obtain ⟨n, hn, hz⟩ := odd_gap (s := Icc N (2*N)) (d := D y) (k := k) hk
    refine ⟨n, hN.trans (mem_Icc.mp hn).1, lt_of_not_ge ?_⟩
    intro hle
    exact (ne_of_gt ((hit y n).mpr hle)) hz


end OMA.R_OeisA38771_conjecture1_R1_H2_R2
