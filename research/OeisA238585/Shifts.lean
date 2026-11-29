import Mathlib

/-!
# Finite fixed shifts cannot cover the primes

An obstruction to using a fixed list of candidate indices in
OeisA238585.conjecture_4, using the Chinese remainder theorem and Dirichlet.
-/

namespace PrimeShiftObstruction

open Nat Finset
open scoped BigOperators

private theorem nthPrime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- A reduced residue class makes all the prescribed shifts composite
past a finite cutoff. -/
theorem finite_shifts_progression (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) :
    ∃ M A C : ℕ, M ≠ 0 ∧ A.Coprime M ∧
      ∀ q > C, q ≡ A [MOD M] → ∀ s ∈ S, ¬ (q + s).Prime := by
  let d (s : ℕ) := Nat.nth Nat.Prime (s + 1)
  have hd (s : ℕ) : (d s).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s + 1)
  have hlt (s : ℕ) : s < d s := (Nat.lt_succ_self s).trans_le (nthPrime_strictMono.id_le _)
  have hp : Set.Pairwise (↑S : Set ℕ) (fun i j => Nat.Coprime (d i) (d j)) := by
    intro i _ j _ hij
    apply (Nat.coprime_primes (hd i) (hd j)).mpr
    intro h
    exact hij (Nat.add_right_cancel (nthPrime_strictMono.injective h))
  let z := Nat.chineseRemainderOfFinset (fun s => d s - s) d S (fun s _ => (hd s).ne_zero) hp
  let M := ∏ s ∈ S, d s
  have hm : M ≠ 0 := (Finset.prod_pos fun s _ => (hd s).pos).ne'
  have hz : (z : ℕ).Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    rw [Nat.coprime_comm]
    apply ((hd s).coprime_iff_not_dvd).mpr
    intro hdiv
    have hv : d s ∣ d s - s := Nat.modEq_zero_iff_dvd.mp <|
      (z.property s hs).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)
    have hpos : 0 < d s - s := Nat.sub_pos_of_lt (hlt s)
    exact (not_le_of_gt (Nat.sub_lt (hd s).pos (hS s hs))) (Nat.le_of_dvd hpos hv)
  refine ⟨M, z, S.sup d, hm, hz, ?_⟩
  intro q hq hqz s hs hsum
  have hmod : q ≡ d s - s [MOD d s] :=
    (hqz.of_dvd (Finset.dvd_prod_of_mem d hs)).trans (z.property s hs)
  have hdiv : d s ∣ q + s := Nat.modEq_zero_iff_dvd.mp <|
    (hmod.add_right s).trans (by
      rw [Nat.sub_add_cancel (hlt s).le]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  have hproper : d s < q + s :=
    ((Finset.le_sup hs).trans_lt hq).trans_le (Nat.le_add_right _ _)
  rcases (Nat.dvd_prime hsum).mp hdiv with h | h
  · exact (hd s).ne_one h
  · exact hproper.ne h

/-- For every finite collection of positive shifts, arbitrarily large primes
make all the shifted values composite. -/
theorem finite_shifts_fail (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) (B : ℕ) :
    ∃ q > B, q.Prime ∧ ∀ s ∈ S, ¬ (q + s).Prime := by
  obtain ⟨M, A, C, hM, hA, hclass⟩ := finite_shifts_progression S hS
  obtain ⟨q, hq, hqp, hqr⟩ := Nat.forall_exists_prime_gt_and_modEq (max B C) hM hA
  exact ⟨q, (le_max_left _ _).trans_lt hq, hqp, hclass q ((le_max_right _ _).trans_lt hq) hqr⟩

/-- Primes where every prescribed shift fails have a divergent sum of log(p)/p. -/
theorem finite_shifts_not_summable (S : Finset ℕ) (hS : ∀ s ∈ S, 0 < s) :
    ¬ Summable ({q : ℕ | q.Prime ∧ ∀ s ∈ S, ¬ (q + s).Prime}.indicator
      (fun q => Real.log (q : ℝ) / q)) := by
  classical
  intro H
  obtain ⟨M, A, C, hM, hA, hclass⟩ := finite_shifts_progression S hS
  have : NeZero M := ⟨hM⟩
  let D (q : ℕ) : ℝ :=
    (if q.Prime then ArithmeticFunction.vonMangoldt.residueClass (A : ZMod M) q else 0) / q
  have hd := ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
    ((ZMod.isUnit_iff_coprime A M).mpr hA)
  have hsmall : Summable ((Set.Iic C).indicator D) := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_Iic C).subset ?_
    intro q hq
    by_contra h
    exact hq (Set.indicator_of_notMem h D)
  have hD_nonneg (q : ℕ) : 0 ≤ D q := by
    dsimp [D]
    split_ifs
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _) (by positivity)
    · simp
  apply hd (Summable.of_nonneg_of_le hD_nonneg ?_ (hsmall.add H))
  intro q
  have hw : 0 ≤ Real.log (q : ℝ) / q := div_nonneg (Real.log_natCast_nonneg q) (by positivity)
  have hi : 0 ≤ ({q : ℕ | q.Prime ∧ ∀ s ∈ S, ¬ (q + s).Prime}.indicator
      (fun q => Real.log (q : ℝ) / q)) q :=
    Set.indicator_apply_nonneg fun _ => hw
  by_cases hc : q ≤ C
  · rw [Set.indicator_of_mem (show q ∈ Set.Iic C from hc)]
    exact le_add_of_nonneg_right hi
  rw [Set.indicator_of_notMem (show q ∉ Set.Iic C from hc), zero_add]
  by_cases hp : q.Prime
  · by_cases hr : (q : ZMod M) = (A : ZMod M)
    · have hm : q ≡ A [MOD M] := (ZMod.natCast_eq_natCast_iff q A M).mp hr
      have hi' : q ∈ {q : ℕ | q.Prime ∧ ∀ s ∈ S, ¬ (q + s).Prime} :=
        ⟨hp, hclass q (lt_of_not_ge hc) hm⟩
      simp [hp, hr, Set.indicator_of_mem hi', ArithmeticFunction.vonMangoldt.residueClass,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simpa [D, hp, hr, ArithmeticFunction.vonMangoldt.residueClass] using hi
  · simp [hp]

/-- For any bound on the witness index, arbitrarily large target indices
fail for every candidate below that bound. -/
theorem a238585_no_bounded_indices (B N : ℕ) :
    ∃ n > N, ∀ p ≤ B,
      ¬ Nat.Prime (Nat.nth Nat.Prime (p - 1) + Nat.nth Nat.Prime (n - 1) + 1) := by
  let shift (p : ℕ) := Nat.nth Nat.Prime (p - 1) + 1
  let S := (range (B + 1)).image shift
  have hS : ∀ s ∈ S, 0 < s := by
    intro s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact Nat.succ_pos _
  obtain ⟨q, hq, hqp, hs⟩ := finite_shifts_fail S hS (Nat.nth Nat.Prime N)
  let n := Nat.count Nat.Prime q + 1
  have he : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hqp
  have hidx : N < Nat.count Nat.Prime q := by
    apply nthPrime_strictMono.lt_iff_lt.mp
    rw [he]
    exact hq
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  intro p hp
  have hpS : shift p ∈ S := Finset.mem_image.mpr ⟨p, mem_range.mpr (by omega), rfl⟩
  have h := hs (shift p) hpS
  dsimp [n, shift] at *
  rw [he]
  simpa [add_comm, add_left_comm, add_assoc] using h

end PrimeShiftObstruction

#print axioms PrimeShiftObstruction.finite_shifts_fail
#print axioms PrimeShiftObstruction.a238585_no_bounded_indices
#print axioms PrimeShiftObstruction.finite_shifts_progression
#print axioms PrimeShiftObstruction.finite_shifts_not_summable
