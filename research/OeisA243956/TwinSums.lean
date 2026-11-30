import Mathlib

/-! Finite certificates and a counting consequence for twin-prime sums. -/

namespace TwinSums

open Finset

def TwinIndex (i : ℕ) : Prop := 0 < i ∧ (6*i-1).Prime ∧ (6*i+1).Prime

def Represents (n : ℕ) : Prop :=
  ∃ i j : ℕ, TwinIndex i ∧ TwinIndex j ∧ i+j = n

/-! The structural trial test follows the merged finite step by @azmiozgen
(PR #62733). This version also proves completeness and uses it for uniqueness. -/

def trial (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel+1 =>
    decide (n < d*d) || (n % d != 0 && trial n (d+1) fuel)

private theorem trial_spec (n : ℕ) : ∀ f m, trial n m f = true → n < (m+f)*(m+f) →
    ∀ d, m ≤ d → d*d ≤ n → ¬d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ hlt d hd hdd
    have h := Nat.mul_le_mul hd hd
    simp only [Nat.add_zero] at hlt
    omega
  | succ f ih =>
    intro m h hlt d hd hdd
    simp only [trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have hh := Nat.mul_le_mul hd hd
      omega
    · rcases Nat.eq_or_lt_of_le hd with rfl | hlt'
      · intro hdvd
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (m+1) h2 (by rwa [show m+1+f = m+(f+1) by omega]) d hlt' hdd

private theorem trial_complete {n : ℕ} (hp : n.Prime) :
    ∀ f m, 2 ≤ m → trial n m f = true := by
  intro f
  induction f with
  | zero => simp [trial]
  | succ f ih =>
    intro m hm
    by_cases hstop : n < m*m
    · simp [trial, hstop]
    have hmod : n % m ≠ 0 := by
      intro h
      have hm2 := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
      rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h) with he | he
      · omega
      · omega
    simp [trial, hstop, hmod, ih (m+1) (by omega)]

def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 1026^2) && trial n 2 1024

theorem isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, ht⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms => trial_spec n 1024 2 ht ?_ m hm (Nat.le_sqrt.1 hms)⟩
  norm_num at hlt ⊢
  exact hlt

theorem isPrimeSmall_iff {n : ℕ} (hsize : n < 1026^2) :
    isPrimeSmall n = true ↔ n.Prime := by
  refine ⟨isPrimeSmall_sound, fun hp => ?_⟩
  norm_num at hsize
  simp [isPrimeSmall, hp.two_le, hsize, trial_complete hp 1024 2 (by decide)]

def smallWitness (n i : ℕ) : Bool :=
  decide (0 < i) && decide (i < n) && isPrimeSmall (6*i-1) && isPrimeSmall (6*i+1) &&
    isPrimeSmall (6*(n-i)-1) && isPrimeSmall (6*(n-i)+1)

theorem witness_sound {n i : ℕ} (h : smallWitness n i = true) : Represents n := by
  simp only [smallWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨i, n-i, ⟨h.1.1.1.1.1, isPrimeSmall_sound h.1.1.1.2, isPrimeSmall_sound h.1.1.2⟩,
    ⟨by have := h.1.1.1.1.2; omega, isPrimeSmall_sound h.1.2, isPrimeSmall_sound h.2⟩, by omega⟩

def unorderedWitnesses (n : ℕ) : List ℕ :=
  (List.range (n/2+1)).filter (smallWitness n)

theorem unorderedWitnesses_iff {n i j : ℕ} (hn : n ≤ 100000)
    (hij : i+j = n) (horder : i ≤ j) :
    i ∈ unorderedWitnesses n ↔ TwinIndex i ∧ TwinIndex j := by
  have hj : j = n-i := by omega
  have hi : i < n/2+1 := by omega
  have allSmall : ∀ k ≤ n, 6*k+1 < 1026^2 := by
    norm_num
    intro k hk
    omega
  subst j
  constructor
  · intro h
    have hh := (List.mem_filter.mp h).2
    simp only [smallWitness, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨⟨hh.1.1.1.1.1, isPrimeSmall_sound hh.1.1.1.2, isPrimeSmall_sound hh.1.1.2⟩,
      ⟨by have := hh.1.1.1.1.2; omega, isPrimeSmall_sound hh.1.2, isPrimeSmall_sound hh.2⟩⟩
  · rintro ⟨⟨hpos, hp1, hp2⟩, ⟨hqpos, hq1, hq2⟩⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hi, ?_⟩
    have hp1' := (isPrimeSmall_iff (show 6*i-1 < 1026^2 by
      have := allSmall i (by omega); omega)).mpr hp1
    have hp2' := (isPrimeSmall_iff (allSmall i (by omega))).mpr hp2
    have hq1' := (isPrimeSmall_iff (show 6*(n-i)-1 < 1026^2 by
      have := allSmall (n-i) (by omega); omega)).mpr hq1
    have hq2' := (isPrimeSmall_iff (allSmall (n-i) (by omega))).mpr hq2
    simp [smallWitness, hpos, show i < n by omega, hp1', hp2', hq1', hq2']

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem representatives_1641 : unorderedWitnesses 1641 = [348] := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem representatives_4089 : unorderedWitnesses 4089 = [682] := by decide +kernel

/-- The only ordered-by-size pair at 1641 is 348 and 1293. -/
theorem unique_1641 (i j : ℕ) (hsum : i+j = 1641) (horder : i ≤ j) :
    (TwinIndex i ∧ TwinIndex j) ↔ i = 348 ∧ j = 1293 := by
  rw [← unorderedWitnesses_iff (by decide) hsum horder, representatives_1641, List.mem_singleton]
  omega

noncomputable def twinIndicesUpTo (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter TwinIndex

/-- If the open tail assertion holds, the twin-prime index count is at least
on the order of the square root of the endpoint. This counts unordered pairs. -/
theorem tail_forces_twin_count (htail : ∀ n : ℕ, 1701 < n → Represents n) (N : ℕ) :
    N-1701 ≤ ((twinIndicesUpTo N).card+1).choose 2 := by
  classical
  let s := twinIndicesUpTo N
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨Nat.add, Nat.add_comm⟩
  have hsub : Icc 1702 N ⊆ s.sym2.image f := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
    obtain ⟨i, j, hi, hj, he⟩ := htail n (by omega)
    have hi' : i ∈ s := by
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.1, by omega⟩, hi⟩
    have hj' : j ∈ s := by
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj.1, by omega⟩, hj⟩
    refine mem_image.mpr ⟨s(i,j), ?_, ?_⟩
    · exact mk_mem_sym2_iff.mpr ⟨hi',hj'⟩
    · simpa [f] using he
  rw [← Finset.card_sym2]
  have h := (card_le_card hsub).trans card_image_le
  simpa [Nat.card_Icc, s] using h

end TwinSums

#print axioms TwinSums.unique_1641
#print axioms TwinSums.representatives_4089
#print axioms TwinSums.tail_forces_twin_count
