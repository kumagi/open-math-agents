import Mathlib

namespace A248197

/-- The structural trial test follows the merged finite step in #62733
and the completeness proof for A243956. It checks integer remainders up to
the square root. The fuel is exhausted only after every possible divisor. -/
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

def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n 2 n

theorem primeCheck_iff {n : ℕ} : primeCheck n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    have hf : n < (2+n)*(2+n) := by
      have hmul := Nat.mul_le_mul_left (2+n) (show 1 ≤ 2+n by omega)
      simp only [mul_one] at hmul
      omega
    rw [Nat.prime_def_le_sqrt]
    exact ⟨h.1, fun d hd hds => trial_spec n n 2 h.2 hf d hd (Nat.le_sqrt.mp hds)⟩
  · intro hp
    simp [primeCheck, hp.two_le, trial_complete hp n 2 (by decide)]

def gapOK (lo p : ℕ) : Bool :=
  (decide (lo ≤ p) && primeCheck p) &&
    (List.range (p-lo)).all (fun i => !(primeCheck (lo+i)))

theorem gap_sound {lo p k : ℕ} (hc : Nat.count Nat.Prime lo = k) (h : gapOK lo p = true) :
    p.Prime ∧ Nat.count Nat.Prime p = k := by
  obtain ⟨hP,hgap⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hL,hP⟩ := Bool.and_eq_true_iff.mp hP
  have hle : lo ≤ p := of_decide_eq_true hL
  have hprime := primeCheck_iff.mp hP
  have hz : Nat.count (fun i => (lo+i).Prime) (p-lo) = 0 := by
    apply Nat.count_of_forall_not
    intro i hi
    intro hp
    have h := List.all_eq_true.mp hgap _ (List.mem_range.mpr hi)
    simp [primeCheck_iff.mpr hp] at h
  have he : p = lo+(p-lo) := by omega
  exact ⟨hprime, by rw [he,Nat.count_add,hc,hz,add_zero]⟩

def sequenceOK : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, p :: ps => gapOK lo p && sequenceOK (p+1) ps

def finalLower : ℕ → List ℕ → ℕ
  | lo, [] => lo
  | _, p :: ps => finalLower (p+1) ps

theorem sequence_end {lo k : ℕ} {ps : List ℕ} (hc : Nat.count Nat.Prime lo = k)
    (h : sequenceOK lo ps = true) : Nat.count Nat.Prime (finalLower lo ps) = k + ps.length := by
  induction ps generalizing lo k with
  | nil => simpa [finalLower] using hc
  | cons p ps ih =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hk⟩ := gap_sound hc hs
    have hp' : Nat.count Nat.Prime (p+1) = k+1 := by rw [Nat.count_succ,if_pos hp,hk]
    have hrec := ih hp' ht
    simpa [finalLower,Nat.add_assoc,Nat.add_comm 1] using hrec

theorem sequence_nth {lo k : ℕ} {ps : List ℕ} (hc : Nat.count Nat.Prime lo = k)
    (h : sequenceOK lo ps = true) (i : ℕ) (hi : i < ps.length) :
    Nat.nth Nat.Prime (k+i) = ps[i] := by
  induction ps generalizing lo k i with
  | nil => simp at hi
  | cons p ps ih =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,hk⟩ := gap_sound hc hs
    cases i with
    | zero => simpa [hk] using Nat.nth_count hp
    | succ i =>
      have hp' : Nat.count Nat.Prime (p+1) = k+1 := by rw [Nat.count_succ,if_pos hp,hk]
      have hrec := ih hp' ht i (by simpa using hi)
      simpa [Nat.add_assoc,Nat.add_comm 1] using hrec

theorem sequenceOK_append {lo : ℕ} (xs ys : List ℕ) :
    sequenceOK lo (xs ++ ys) = (sequenceOK lo xs && sequenceOK (finalLower lo xs) ys) := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, sequenceOK, finalLower, ih, Bool.and_assoc]

end A248197

#print axioms A248197.sequence_nth
