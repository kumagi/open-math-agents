import AffineRuns
import Pratt

/-! Soundness of a finite recurrence replay using complete factorizations. -/

namespace A166944Replay

open OeisA166944 A166944Records A166944Certificates

set_option autoImplicit false

structure State where
  index : ℕ
  value : ℕ
  maximum : ℕ

/-- A strict record at a specified position above five has the predicted alignment and primality. -/
def RecordClaim (n : ℕ) : Prop :=
  5 < d n → (∀ k, 2 ≤ k → k < n → d k < d n) →
    n = d n+2 ∧ a (n-1) = 2*d n ∧ IsGreaterTwinPrime (d n)

/-- Information preserved after each verified interval. -/
def Known (s : State) : Prop :=
  2 ≤ s.index ∧ a s.index = s.value ∧
  (∀ j, 2 ≤ j → j ≤ s.index → d j ≤ s.maximum) ∧
  (∃ j, 2 ≤ j ∧ j ≤ s.index ∧ d j = s.maximum) ∧
  (∀ j, 2 ≤ j → j ≤ s.index → RecordClaim j)

theorem initial : Known ⟨2, 4, 2⟩ := by
  have h : d 2 = 2 := by decide
  refine ⟨le_rfl, a_2, ?_, ⟨2, le_rfl, le_rfl, h⟩, ?_⟩
  · intro j h2 hj
    have : j = 2 := by change j ≤ 2 at hj; omega
    rw [this, h]
  · intro j h2 hj
    have : j = 2 := by change j ≤ 2 at hj; omega
    subst j
    intro hgt
    omega

/-- Check both offset factorizations and the latest index before their first hits. -/
def quietCheck (s : State) (last : ℕ) (evenFactors oddFactors : List ℕ) : Bool :=
  decide (s.index ≤ last ∧ evenFactors.prod = s.value-s.index-1 ∧
    oddFactors.prod = s.value-s.index-1+2) &&
  (evenFactors.all fun p => decide (last < nextIndex s.index (2*p) 0)) &&
  (oddFactors.all fun p => decide (last < nextIndex s.index (2*p) (p+2)))

theorem value_of_quietCheck {s : State} {last : ℕ} {es os : List ℕ}
    (hs : Known s) (he : es.Forall Nat.Prime) (ho : os.Forall Nat.Prime)
    (h : quietCheck s last es os = true) {j : ℕ} (hlow : s.index ≤ j) (hj : j ≤ last) :
    a j = s.value+(j-s.index) := by
  simp only [quietCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨_, hpe, hpo⟩, hce⟩, hco⟩ := h
  have hval := hs.2.1
  have heq : es.prod = offset s.index := by simpa [offset, hval] using hpe
  have hoq : os.prod = offset s.index+2 := by simpa [offset, hval] using hpo
  rw [← hval]
  apply a_add_before_prime_hits hs.1 hlow
  · intro p hp hd
    exact hj.trans_lt (hce p (mem_of_prime_dvd_prod hp he (heq ▸ hd)))
  · intro p hp hd
    exact hj.trans_lt (hco p (mem_of_prime_dvd_prod hp ho (hoq ▸ hd)))

theorem difference_of_quietCheck {s : State} {last : ℕ} {es os : List ℕ}
    (hs : Known s) (he : es.Forall Nat.Prime) (ho : os.Forall Nat.Prime)
    (h : quietCheck s last es os = true) {j : ℕ} (hlow : s.index < j) (hj : j ≤ last) :
    d j = 1 := by
  have hval := value_of_quietCheck hs he ho h hlow.le hj
  have hprev := value_of_quietCheck hs he ho h (j := j-1) (by omega) (by omega)
  unfold d
  omega

def before (s : State) (n : ℕ) : ℕ := s.value+(n-1-s.index)

def increment (s : State) (n : ℕ) : ℕ := (adjustedIndex n).gcd (before s n)

def advance (s : State) (n : ℕ) : State :=
  ⟨n, before s n+increment s n, max s.maximum (increment s n)⟩

/-- Include one nonunit event after a certified unit interval. -/
theorem checked_advance {s : State} {n : ℕ} {es os : List ℕ}
    (hs : Known s) (he : es.Forall Nat.Prime) (ho : os.Forall Nat.Prime)
    (hnext : s.index < n) (hquiet : quietCheck s (n-1) es os = true)
    (hrecord : increment s n ≤ s.maximum ∨ increment s n ≤ 5 ∨
      (n = increment s n+2 ∧ before s n = 2*increment s n ∧
        IsGreaterTwinPrime (increment s n))) :
    Known (advance s n) := by
  have hview := hs
  obtain ⟨h2, _, hmax, ⟨k, hk2, hks, hkmax⟩, hclaims⟩ := hview
  have hn2 : 2 ≤ n := by omega
  have hbefore : a (n-1) = before s n :=
    value_of_quietCheck hs he ho hquiet (by omega) le_rfl
  have hafter : a n = before s n+increment s n := by
    rw [a_step hn2, hbefore]
    rfl
  have hd : d n = increment s n := by unfold d; omega
  have hm : 2 ≤ s.maximum := by
    have hbase := hmax 2 le_rfl h2
    have hd2 : d 2 = 2 := by decide
    omega
  refine ⟨hn2, hafter, ?_, ?_, ?_⟩
  · intro j hj2 hjn
    change j ≤ n at hjn
    change d j ≤ max s.maximum (increment s n)
    by_cases hjs : j ≤ s.index
    · exact (hmax j hj2 hjs).trans (le_max_left ..)
    by_cases hje : j = n
    · rw [hje, hd]
      exact le_max_right ..
    have hu := difference_of_quietCheck hs he ho hquiet (j := j) (by omega) (by omega)
    rw [hu]
    exact (show 1 ≤ s.maximum by omega).trans (le_max_left ..)
  · change ∃ j, 2 ≤ j ∧ j ≤ n ∧ d j = max s.maximum (increment s n)
    by_cases hle : increment s n ≤ s.maximum
    · exact ⟨k, hk2, hks.trans hnext.le, hkmax.trans (max_eq_left hle).symm⟩
    · exact ⟨n, hn2, le_rfl, hd.trans (max_eq_right (Nat.le_of_not_ge hle)).symm⟩
  · intro j hj2 hjn
    change j ≤ n at hjn
    by_cases hjs : j ≤ s.index
    · exact hclaims j hj2 hjs
    intro h5 hstrict
    by_cases heq : j = n
    · subst j
      rw [hd] at h5 hstrict ⊢
      rw [hbefore]
      rcases hrecord with hlow | hsmall | hgood
      · have hcontra := hstrict k hk2 (hks.trans_lt hnext)
        omega
      · omega
      · exact hgood
    · have hu := difference_of_quietCheck hs he ho hquiet (j := j) (by omega) (by omega)
      omega

def finish (s : State) (last : ℕ) : State :=
  ⟨last, s.value+(last-s.index), s.maximum⟩

theorem checked_finish {s : State} {last : ℕ} {es os : List ℕ}
    (hs : Known s) (he : es.Forall Nat.Prime) (ho : os.Forall Nat.Prime)
    (hsl : s.index ≤ last) (h : quietCheck s last es os = true) :
    Known (finish s last) := by
  have hview := hs
  obtain ⟨h2, _, hmax, ⟨k, hk2, hks, hkmax⟩, hclaims⟩ := hview
  have hm : 2 ≤ s.maximum := by
    have hbase := hmax 2 le_rfl h2
    have hd2 : d 2 = 2 := by decide
    omega
  refine ⟨h2.trans hsl, value_of_quietCheck hs he ho h hsl le_rfl, ?_,
    ⟨k, hk2, hks.trans hsl, hkmax⟩, ?_⟩
  · intro j hj2 hjn
    change j ≤ last at hjn
    change d j ≤ s.maximum
    by_cases hjs : j ≤ s.index
    · exact hmax j hj2 hjs
    have hu := difference_of_quietCheck hs he ho h (j := j) (by omega) hjn
    omega
  · intro j hj2 hjn
    change j ≤ last at hjn
    by_cases hjs : j ≤ s.index
    · exact hclaims j hj2 hjs
    have hu := difference_of_quietCheck hs he ho h (j := j) (by omega) hjn
    intro h5
    omega

end A166944Replay

#print axioms A166944Replay.checked_advance
#print axioms A166944Replay.checked_finish
