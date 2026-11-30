import FormalConjectures.OEIS.«238585»
import Mathlib.NumberTheory.PrimesCongruentOne

/-! No bounded list of prime indices supplies a witness for any of the five variants. -/

namespace A238585

open Finset

/-- One-based prime indexing, as in the statement of A238585. -/
noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime (i-1)

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem composite_of_proper_dvd {divisor n : ℕ}
    (hl : 1 < divisor) (hn : divisor < n) (hd : divisor ∣ n) : ¬n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

/-- At arbitrarily large indices, every candidate using an index up to B is
composite in all the variants simultaneously. The modulus is a product of
the divisors obtained by replacing the outer prime by one. -/
theorem obstruction (B N : ℕ) : ∃ n, max B N < n ∧ ∀ i ≤ B,
    ¬ (primeAt i ^ 2+(primeAt n-1)^2).Prime ∧
    ¬ (primeAt n ^ 2+(primeAt i-1)^2).Prime ∧
    ¬ (primeAt i+primeAt n+1).Prime ∧
    ¬ (primeAt i ^ 2+primeAt n ^ 2-1).Prime := by
  classical
  let weight (j : ℕ) := primeAt j*(primeAt j+2)*((primeAt j-1)^2+1)
  let M := ∏ j ∈ range (B+1), weight j
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => by
    have hj := (primeAt_prime j).pos
    dsimp [weight]
    positivity)
  obtain ⟨P, hP, hlarge, hcongr⟩ := Nat.exists_prime_gt_modEq_one (k := M) (primeAt (max B N+1)) hM
  obtain ⟨t, _, ht⟩ := Nat.exists_lt_card_nth_eq hP
  let n := t+1
  have hn : primeAt n = P := by simpa [primeAt, n] using ht
  have hindex : max B N < n := by
    have hh : Nat.nth Nat.Prime (max B N) < Nat.nth Nat.Prime t := by
      simpa [primeAt, ht] using hlarge
    have hh' := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hh
    omega
  have hP2 := hP.two_le
  have hd1 : M ∣ P-1 := Nat.ModEq.dvd' hcongr.symm
  have hd2 : M ∣ P^2-1 := Nat.ModEq.dvd' (by simpa using (hcongr.pow 2).symm)
  refine ⟨n, hindex, fun i hi => ?_⟩
  rw [hn]
  let q := primeAt i
  have hq : 2 ≤ q := (primeAt_prime i).two_le
  have hweight : q*(q+2)*((q-1)^2+1) ∣ M :=
    dvd_prod_of_mem weight (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hqM : q ∣ M := (dvd_mul_right q (q+2)).trans ((dvd_mul_right _ _).trans hweight)
  have hcM : q+2 ∣ M := (dvd_mul_left (q+2) q).trans ((dvd_mul_right _ _).trans hweight)
  have hbM : (q-1)^2+1 ∣ M := (dvd_mul_left _ _).trans hweight
  have hqP : q ∣ P-1 := hqM.trans hd1
  have hqP2 : q ∣ P^2-1 := hqM.trans hd2
  have hqSq : q ∣ q^2 := by rw [pow_two]; exact dvd_mul_right q q
  have hpos : 1 < P^2 := by nlinarith
  change ¬(q^2+(P-1)^2).Prime ∧ ¬(P^2+(q-1)^2).Prime ∧
    ¬(q+P+1).Prime ∧ ¬(q^2+P^2-1).Prime
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply composite_of_proper_dvd (divisor := q) (by omega)
    · nlinarith
    · exact dvd_add hqSq (hqP.trans (by rw [pow_two]; exact dvd_mul_right _ _))
  · apply composite_of_proper_dvd (divisor := (q-1)^2+1)
    · have h := Nat.pow_pos (by omega : 0 < q-1) (n := 2)
      omega
    · omega
    rw [show P^2+(q-1)^2 = (P^2-1)+((q-1)^2+1) by omega]
    exact dvd_add (hbM.trans hd2) (dvd_refl _)
  · apply composite_of_proper_dvd (divisor := q+2) (by omega) (by omega)
    rw [show q+P+1 = (q+2)+(P-1) by omega]
    exact dvd_add (dvd_refl _) (hcM.trans hd1)
  · have hqsq : q < q^2 := by nlinarith
    apply composite_of_proper_dvd (divisor := q) (by omega) (by omega)
    rw [show q^2+P^2-1 = q^2+(P^2-1) by omega]
    exact dvd_add hqSq hqP2

end A238585

#print axioms A238585.obstruction
