import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import Mathlib.FieldTheory.Finite.Basic

/-! The first-kind exact-length conjecture is equivalent to unbounded prime prefixes. -/

namespace CunninghamFirstKind

open CunninghamChain

def PrimePrefix (p k : ℕ) : Prop :=
  ∀ i < k, (firstKindTerm p i).Prime

theorem term_shift (p i j : ℕ) :
    firstKindTerm (firstKindTerm p i) j = firstKindTerm p (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    change 2 * firstKindTerm (firstKindTerm p i) j + 1 = 2 * firstKindTerm p (i+j) + 1
    rw [ih]

theorem term_succ_closed (p i : ℕ) :
    firstKindTerm p i + 1 = 2^i * (p+1) := by
  induction i with
  | zero => simp [firstKindTerm]
  | succ i ih =>
    rw [firstKindTerm, pow_succ, mul_assoc, mul_comm 2 (p+1), ← mul_assoc, ← ih]
    omega

theorem term_index_strict (p : ℕ) : StrictMono (firstKindTerm p) :=
  strictMono_nat_of_lt_succ (fun i => by simp only [firstKindTerm]; omega)

theorem index_le_term (p i : ℕ) : i ≤ firstKindTerm p i := by
  induction i with
  | zero => omega
  | succ i ih => simp only [firstKindTerm]; omega

theorem eventually_composite (p : ℕ) : ∃ i, ¬ (firstKindTerm p i).Prime := by
  rcases p with _ | p
  · exact ⟨0, Nat.not_prime_zero⟩
  let q := firstKindTerm (p+1) 1
  have hq : q = 2*(p+1)+1 := rfl
  have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [hq]
    omega)
  let j := Nat.totient q
  have hj : 0 < j := Nat.totient_pos.mpr (by omega)
  have hpow : 2^j ≡ 1 [MOD q] := Nat.ModEq.pow_totient hc
  have hq1 : q+1 ≡ 1 [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).add_right 1
  have h : firstKindTerm (p+1) (1+j) + 1 ≡ 0 + 1 [MOD q] := by
    rw [← term_shift, term_succ_closed]
    simpa [q] using hpow.mul hq1
  have hdvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h)
  have hlt : q < firstKindTerm (p+1) (1+j) := term_index_strict _ (by omega)
  refine ⟨1+j, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd q hdvd with hbad | hbad <;> omega

theorem exact_suffix {p t : ℕ} (h : IsFirstKindChainOfLength p t) {k : ℕ}
    (hk : 0 < k) (hkt : k ≤ t) :
    IsFirstKindChainOfLength (firstKindTerm p (t-k)) k := by
  refine ⟨hk, fun i hi => ?_, ?_⟩
  · rw [term_shift]
    exact h.2.1 _ (by omega)
  · rw [term_shift, Nat.sub_add_cancel hkt]
    exact h.2.2

theorem exists_terminating_extension {p t : ℕ} (ht : 0 < t) (h : PrimePrefix p t) :
    ∃ j, t ≤ j ∧ IsFirstKindChainOfLength p j := by
  classical
  let j := Nat.find (eventually_composite p)
  have hj : ¬(firstKindTerm p j).Prime := Nat.find_spec (eventually_composite p)
  have hle : t ≤ j := by
    by_contra! hlt
    exact hj (h j hlt)
  exact ⟨j, hle, ht.trans_le hle, fun i hi => by
    by_contra hn
    exact (Nat.find_min (eventually_composite p) hi) hn, hj⟩

theorem arbitrarily_long_prefix_iff_infinitely_many_exact :
    (∀ k : ℕ, ∃ p, PrimePrefix p k) ↔
      ∀ k : ℕ, 2 ≤ k → Set.Infinite {p : ℕ | IsFirstKindChainOfLength p k} := by
  constructor
  · intro h k hk
    rw [Set.infinite_iff_exists_gt]
    intro b
    obtain ⟨p,hp⟩ := h (b+k+1)
    obtain ⟨j,hj,hchain⟩ := exists_terminating_extension (by omega) hp
    refine ⟨firstKindTerm p (j-k), exact_suffix hchain (by omega) (by omega), ?_⟩
    have hh := index_le_term p (j-k)
    omega
  · intro h k
    obtain ⟨p,hp⟩ := (h (max 2 k) (le_max_left _ _)).nonempty
    change IsFirstKindChainOfLength p (max 2 k) at hp
    exact ⟨p, fun i hi => hp.2.1 i (hi.trans_le (le_max_right _ _))⟩

/-- For every modulus, one residue class avoids divisibility at every term. -/
theorem admissible (q : ℕ) (hq : 2 ≤ q) :
    ∃ p, ∀ i, ¬q ∣ firstKindTerm p i := by
  refine ⟨q-1, fun i hd => ?_⟩
  have h := term_succ_closed (q-1) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
  have h1 : q ∣ firstKindTerm (q-1) i + 1 := by
    rw [h]
    exact dvd_mul_left q _
  have h2 : q ∣ 1 := by simpa using Nat.dvd_sub h1 hd
  exact (by omega : ¬ q ≤ 1) (Nat.le_of_dvd (by decide) h2)

end CunninghamFirstKind

#print axioms CunninghamFirstKind.arbitrarily_long_prefix_iff_infinitely_many_exact
#print axioms CunninghamFirstKind.admissible
