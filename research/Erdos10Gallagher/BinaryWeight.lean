import FormalConjectures.ErdosProblems.«10»
import Mathlib.Data.Nat.BitIndices
import Pratt

/-! The minimal number of powers of two in a sum equals its binary weight. -/

namespace GallagherBinaryWeight

/-- The number of nonzero bits in the base-two representation. -/
def weight (n : ℕ) : ℕ := n.bitIndices.length

theorem weight_add_two_pow (n e : ℕ) : weight (n + 2^e) ≤ weight n + 1 := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, weight]
    let m := n/2
    have hm : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    have hn' : n = 2*m ∨ n = 2*m+1 := by dsimp [m]; omega
    rcases hn' with h | h
    · cases e with
      | zero => simp [h, weight]
      | succ e =>
        rw [h, pow_succ', ← Nat.mul_add]
        simpa [weight] using ih m hm e
    · cases e with
      | zero =>
        rw [h, show 2*m+1+2^0 = 2*(m+2^0) by omega]
        have hr := ih m hm 0
        simp only [weight, Nat.bitIndices_two_mul, Nat.bitIndices_two_mul_add_one,
          List.length_map, List.length_cons] at hr ⊢
        omega
      | succ e =>
        rw [h, show 2*m+1+2^(e+1) = 2*(m+2^e)+1 by rw [pow_succ']; omega]
        have hr := ih m hm e
        simp only [weight, Nat.bitIndices_two_mul_add_one,
          List.length_map, List.length_cons] at hr ⊢
        omega

theorem weight_sum_le_card (powers : Multiset ℕ) :
    weight (powers.map (fun e => 2^e)).sum ≤ powers.card := by
  induction powers using Multiset.induction_on with
  | empty => simp [weight]
  | cons e powers ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.add_comm (2^e)]
    exact (weight_add_two_pow _ _).trans (Nat.succ_le_succ ih)

/-- The representation set can be tested by binary weight after subtracting one prime. -/
theorem mem_iff_binary_weight (n k : ℕ) :
    n ∈ Erdos10.sumPrimeAndTwoPows k ↔
      ∃ p ≤ n, p.Prime ∧ weight (n-p) ≤ k := by
  constructor
  · rintro ⟨p,powers,hp,hk,rfl⟩
    refine ⟨p, Nat.le_add_right _ _, hp, ?_⟩
    simpa using (weight_sum_le_card powers).trans hk
  · rintro ⟨p,hpn,hp,hk⟩
    refine ⟨p, ((n-p).bitIndices : Multiset ℕ), hp, ?_, ?_⟩
    · simpa [weight] using hk
    · simp [Nat.add_sub_of_le hpn]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem example_prime : (1117175107 : ℕ).Prime := by
  refine CunninghamPratt.certify 1117175107 14 [2,3,61,353,8647]
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem odd_example_three : 1117175145 ∈ Erdos10.sumPrimeAndTwoPows 3 := by
  refine ⟨1117175107, ([1,2,5] : List ℕ), example_prime, ?_, ?_⟩ <;> decide +kernel

theorem even_example_four : 1117175146 ∈ Erdos10.sumPrimeAndTwoPows 4 := by
  refine ⟨1117175107, ([0,1,2,5] : List ℕ), example_prime, ?_, ?_⟩ <;> decide +kernel


/-- An even integer either uses the prime two, or can be represented by
adding the power one to a representation of its odd predecessor. -/
theorem even_mem_succ_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n) :
    n ∈ Erdos10.sumPrimeAndTwoPows (k+1) ↔
      weight (n-2) ≤ k+1 ∨ n-1 ∈ Erdos10.sumPrimeAndTwoPows k := by
  rw [mem_iff_binary_weight, mem_iff_binary_weight]
  constructor
  · rintro ⟨p,hpn,hp,hweight⟩
    by_cases hp2 : p = 2
    · exact Or.inl (hp2 ▸ hweight)
    · have hpo := hp.odd_of_ne_two hp2
      obtain ⟨a,ha⟩ := he
      obtain ⟨b,hb⟩ := hpo
      let d := a-b-1
      have h1 : n-p = 2*d+1 := by dsimp [d]; omega
      have h2 : n-1-p = 2*d := by dsimp [d]; omega
      refine Or.inr ⟨p, by omega, hp, ?_⟩
      rw [h1] at hweight
      rw [h2]
      simpa [weight] using hweight
  · rintro (h | ⟨p,hpn,hp,hweight⟩)
    · exact ⟨2,hn,Nat.prime_two,h⟩
    · have hw := weight_add_two_pow (n-1-p) 0
      rw [show n-1-p+2^0 = n-p by omega] at hw
      exact ⟨p,by omega,hp,hw.trans (Nat.add_le_add_right hweight 1)⟩

end GallagherBinaryWeight

#print axioms GallagherBinaryWeight.mem_iff_binary_weight

#print axioms GallagherBinaryWeight.odd_example_three
#print axioms GallagherBinaryWeight.even_example_four

#print axioms GallagherBinaryWeight.even_mem_succ_iff
