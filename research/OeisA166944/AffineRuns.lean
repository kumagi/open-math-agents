import FormalConjectures.OEIS.«166944»

/-! The recurrence on an interval of unit increments. -/

set_option autoImplicit false

open OeisA166944

namespace A166944Records

/-- The index argument used in the defining gcd. -/
def adjustedIndex (n : ℕ) : ℕ := if n%2 = 0 then n else n-2

private theorem a_step {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n-1)+(adjustedIndex n).gcd (a (n-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, adjustedIndex, Nat.add_sub_cancel]
  split <;> rfl

private theorem adjustedIndex_pos {n : ℕ} (hn : 2 ≤ n) : 0 < adjustedIndex n := by
  unfold adjustedIndex
  split <;> omega

/-- Every positive increment from index two gives the global linear lower bound. -/
theorem a_ge {n : ℕ} (hn : 2 ≤ n) : n+2 ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 2
    · have eq : n = 1 := by omega
      subst n
      decide
    · have h2 : 2 ≤ n := by omega
      have hprev := ih h2
      have hstep := a_step hn
      rw [Nat.add_sub_cancel] at hstep
      have hpos := Nat.gcd_pos_of_pos_left (a n) (adjustedIndex_pos hn)
      omega

/-- From index two, every sequence value has the parity of its index. -/
theorem value_parity {n : ℕ} (hn : 2 ≤ n) : a n%2 = n%2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hs : n < 2
    · have eq : n = 1 := by omega
      subst n
      decide
    · have hstep := a_step hn
      rw [Nat.add_sub_cancel] at hstep
      let g := (adjustedIndex (n+1)).gcd (a n)
      have hi := ih (by omega)
      have g2 : g%2 = 1 := by
        by_contra! hz
        have hd : 2 ∣ g := Nat.dvd_of_mod_eq_zero (by omega)
        by_cases he : (n+1)%2 = 0
        · have h2 : 2 ∣ a n := hd.trans (Nat.gcd_dvd_right _ _)
          have hr := Nat.mod_eq_zero_of_dvd h2
          omega
        · have h2 : 2 ∣ adjustedIndex (n+1) := hd.trans (Nat.gcd_dvd_left _ _)
          have hr := Nat.mod_eq_zero_of_dvd h2
          rw [adjustedIndex, if_neg he] at hr
          omega
      change a (n+1) = a n+g at hstep
      rw [hstep, Nat.add_mod, hi, g2]
      omega

/-- Every difference past index two is odd. -/
theorem difference_odd {n : ℕ} (hn : 3 ≤ n) : d n%2 = 1 := by
  have hprev := value_parity (show 2 ≤ n-1 by omega)
  have hcur := value_parity (show 2 ≤ n by omega)
  have hstep := a_step (show 2 ≤ n by omega)
  have hd : d n = (adjustedIndex n).gcd (a (n-1)) := by
    unfold d
    rw [hstep, Nat.add_sub_cancel_left]
  have hsum : a n = a (n-1)+d n := by rw [hd]; exact hstep
  have hmod := congrArg (· % 2) hsum
  rw [Nat.add_mod, hprev, hcur] at hmod
  have := Nat.mod_lt (d n) (show 0 < 2 by decide)
  omega

/-- The constant offset while successive increments stay equal to one. -/
def offset (s : ℕ) : ℕ := a s-s-1

private theorem offset_odd {s : ℕ} (hs : 2 ≤ s) : Odd (offset s) := by
  have hl := a_ge hs
  have hp := value_parity hs
  exact ⟨(offset s-1)/2, by unfold offset at *; omega⟩

/-- The gcd at a proposed step if all previous increments after s were one. -/
def affineGcd (s n : ℕ) : ℕ :=
  if n%2 = 0 then n.gcd (offset s) else (n-2).gcd (offset s+2)

theorem affine_gcd_eq {s n : ℕ} (hs : 2 ≤ s) (hn : s < n) :
    (adjustedIndex n).gcd (a s+(n-1-s)) = affineGcd s n := by
  have h := a_ge hs
  have hval : a s+(n-1-s) = n+offset s := by unfold offset; omega
  rw [hval]
  unfold adjustedIndex affineGcd
  split <;> rename_i hpar
  · rw [Nat.add_comm n, Nat.gcd_add_self_right]
  · rw [show n+offset s = (offset s+2)+(n-2) by omega,
      Nat.gcd_add_self_right]

/-- An interval with unit affine gcds can be skipped in the original sequence. -/
theorem a_add_of_affineGcd_one {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (h : ∀ j, s < j → j ≤ t → affineGcd s j = 1) :
    a t = a s+(t-s) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hst
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (Nat.le_add_right _ _) (fun j hj hlo => h j hj (by omega))
    have hn : s < s+(r+1) := by omega
    rw [a_step (by omega), show s+(r+1)-1 = s+r by omega, hprev]
    have hG := affine_gcd_eq hs hn
    rw [show s+(r+1)-1-s = s+r-s by omega] at hG
    rw [hG, h _ hn (le_refl _)]
    omega

/-- The first index strictly after s with the specified residue. -/
def nextIndex (s modulus residue : ℕ) : ℕ :=
  if s%modulus < residue then s+(residue-s%modulus)
  else s+(modulus-(s%modulus-residue))

theorem nextIndex_spec {s M r : ℕ} (hM : 0 < M) (hr : r < M) :
    s < nextIndex s M r ∧ nextIndex s M r ≤ s+M ∧ nextIndex s M r%M = r := by
  have hm := Nat.mod_lt s hM
  unfold nextIndex
  split <;> rename_i hc
  · have he : s%M+(r-s%M) = r := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod, he, Nat.mod_eq_of_lt hr]
  · have he : s%M+(M-(s%M-r)) = M+r := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [← Nat.mod_add_mod, he, Nat.add_mod_left, Nat.mod_eq_of_lt hr]

theorem nextIndex_le {s M r n : ℕ} (hM : 0 < M) (hr : r < M) (hsn : s < n)
    (hmod : n%M = r) : nextIndex s M r ≤ n := by
  obtain ⟨_, htop, hres⟩ := nextIndex_spec (s := s) hM hr
  by_contra! h
  have hm : n ≡ nextIndex s M r [MOD M] := hmod.trans hres.symm
  have hd := (Nat.modEq_iff_dvd' h.le).mp hm
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

private theorem not_two_dvd_of_odd {n : ℕ} (hn : Odd n) : ¬ 2 ∣ n := by
  obtain ⟨k,hk⟩ := hn
  rintro ⟨m,hm⟩
  omega

private theorem odd_mod_two_mul_prime {n p : ℕ} (hn : 3 ≤ n)
    (ho : n%2 ≠ 0) (hp : 2 < p) (hd : p ∣ n-2) :
    n%(2*p) = p+2 := by
  obtain ⟨q,hq⟩ := hd
  have hodd : Odd (n-2) := ⟨(n-3)/2, by omega⟩
  obtain ⟨t,ht⟩ := (Nat.odd_mul.mp (hq ▸ hodd)).2
  have hmul : p*q = (2*p)*t+p := by rw [ht]; ring
  have hval : n = (2*p)*t+(p+2) := by omega
  have hmod : (2*p)*t%(2*p) = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
  rw [hval, Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- A bound preceding every factor's first possible hit certifies a whole
interval of unit steps. Even hits are at residue zero modulo 2p, and odd
hits are at residue p+2. -/
theorem a_add_before_prime_hits {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (he : ∀ p, p.Prime → p ∣ offset s → t < nextIndex s (2*p) 0)
    (ho : ∀ p, p.Prime → p ∣ offset s+2 → t < nextIndex s (2*p) (p+2)) :
    a t = a s+(t-s) := by
  apply a_add_of_affineGcd_one hs hst
  intro j hsj hj
  by_contra h
  have hoff := offset_odd hs
  have hoff2 : Odd (offset s+2) := hoff.add_even (by decide)
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  unfold affineGcd at hd
  split at hd <;> rename_i hpar
  · have hdB : p ∣ offset s := hd.trans (Nat.gcd_dvd_right _ _)
    have hdJ : p ∣ j := hd.trans (Nat.gcd_dvd_left _ _)
    have hnd : ¬2 ∣ p := fun hd => not_two_dvd_of_odd hoff (hd.trans hdB)
    have hco : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr hnd
    have hd' : 2*p ∣ j := hco.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hpar) hdJ
    have hpos : 0 < 2*p := Nat.mul_pos (by decide) hp.pos
    have hle := nextIndex_le hpos hpos hsj (Nat.mod_eq_zero_of_dvd hd')
    exact (not_lt_of_ge (hle.trans hj)) (he p hp hdB)
  · have hdB : p ∣ offset s+2 := hd.trans (Nat.gcd_dvd_right _ _)
    have hdJ : p ∣ j-2 := hd.trans (Nat.gcd_dvd_left _ _)
    have hgt : 2 < p := by
      have hlo := hp.two_le
      have hne : p ≠ 2 := fun hz => not_two_dvd_of_odd hoff2 (hz ▸ hdB)
      omega
    have hmod := odd_mod_two_mul_prime (by omega) hpar hgt hdJ
    have hle := nextIndex_le (by omega : 0 < 2*p) (by omega : p+2 < 2*p) hsj hmod
    exact (not_lt_of_ge (hle.trans hj)) (ho p hp hdB)

/-- In particular, every difference record above five is odd. -/
theorem record_odd {R : ℕ} (hR : 5 < R) (h : IsDifferenceRecord R) : R%2 = 1 := by
  obtain ⟨n,hn,hd,_⟩ := h
  have hn3 : 3 ≤ n := by
    by_contra! hn3
    have h2 : n = 2 := by omega
    subst n
    have hr : d 2 = 2 := by decide
    omega
  rw [← hd]
  exact difference_odd hn3

end A166944Records

#print axioms A166944Records.difference_odd
#print axioms A166944Records.a_add_of_affineGcd_one
#print axioms A166944Records.nextIndex_le
#print axioms A166944Records.a_add_before_prime_hits
#print axioms A166944Records.record_odd
