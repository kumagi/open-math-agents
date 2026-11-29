import Mathlib
import FormalConjectures.OEIS.«108866»

/-!
# Modular identities for the weighted harmonic primality criterion

The main theorem is valuation_recurrence. The proof uses complete
blocks of units modulo prime powers, a reflected factorial product,
and the binomial identity for the weighted harmonic sum.
-/

namespace A108866Core

open scoped BigOperators

/-- An elementary square-zero product expansion. -/
theorem squareZeroProd {ι R : Type*} [CommRing R] (s : Finset ι) (c : R)
    (f : ι → R) (h : c ^ 2 = 0) :
    ∏ i ∈ s, (1 + c * f i) = 1 + c * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    calc
      (1 + c * f a) * (1 + c * ∑ i ∈ t, f i) =
          1 + c * (f a + ∑ i ∈ t, f i) + c ^ 2 * (f a * ∑ i ∈ t, f i) := by ring
      _ = 1 + c * (f a + ∑ i ∈ t, f i) := by rw [h, zero_mul, add_zero]

/-- The inverse squares of the units of a prime-power residue ring sum to zero. -/
theorem sum_inverse_sq_units (p a : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    [NeZero (p ^ a)] :
    (∑ u : (ZMod (p ^ a))ˣ, ((↑(u⁻¹) : ZMod (p ^ a)) ^ 2)) = 0 := by
  let R := ZMod (p ^ a)
  have hcop (k : ℕ) (hk : 0 < k) (hkp : k < p) : k.Coprime (p ^ a) :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)).symm).pow_right a
  let t : Rˣ := ZMod.unitOfCoprime 2 (hcop 2 (by omega) (by omega))
  have ht : (t : R) = 2 := by
    simp [t]
  have htinv : (2 : R) * (↑(t⁻¹) : R) = 1 := by
    rw [← ht]
    exact Units.mul_inv t
  let S : R := ∑ u : Rˣ, (↑(u⁻¹) : R)^2
  have hS : (↑(t⁻¹) : R)^2 * S = S := by
    have hEquiv := Equiv.sum_comp (Equiv.mulLeft t) (fun u : Rˣ => (↑(u⁻¹) : R)^2)
    change (∑ u : Rˣ, (↑((t * u)⁻¹) : R)^2) = _ at hEquiv
    simp only [mul_inv_rev, Units.val_mul, mul_pow] at hEquiv
    rw [Finset.mul_sum]
    simpa only [S, mul_comm] using hEquiv
  have hMul : (2 : R)^2 * S = S := calc
    (2 : R)^2 * S = (2 : R)^2 * ((↑(t⁻¹) : R)^2 * S) := by rw [hS]
    _ = ((2 : R) * (↑(t⁻¹) : R))^2 * S := by ring
    _ = S := by rw [htinv, one_pow, one_mul]
  have hZero : (3 : R) * S = 0 := by linear_combination hMul
  have hUnit : IsUnit (3 : R) := by
    exact (ZMod.isUnit_iff_coprime 3 (p ^ a)).mpr (hcop 3 (by omega) hp3)
  obtain ⟨u, hu⟩ := hUnit
  exact (Units.mul_right_inj u).mp (by simpa only [hu, mul_zero] using hZero)


open Finset

/-- View the unit sum as a sum over its natural residue representatives. -/
theorem sum_inverse_sq_residues (p a : ℕ) (hp : p.Prime) (hp3 : 3 < p) (ha : 0 < a) :
    (∑ i ∈ range (p ^ a) with ¬ p ∣ i, ((i : ZMod (p ^ a))⁻¹)^2) = 0 := by
  classical
  let R := ZMod (p ^ a)
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have hdiv : p ∣ p ^ a := dvd_pow_self p ha.ne'
  have hCoprime (k : ℕ) (hk : ¬ p ∣ k) : k.Coprime (p ^ a) :=
    ((hp.coprime_iff_not_dvd.mpr hk).symm).pow_right a
  have heq : (∑ u : Rˣ, (↑(u⁻¹) : R)^2) =
      ∑ i ∈ range (p ^ a) with ¬ p ∣ i, ((i : R)⁻¹)^2 := by
    refine Finset.sum_bij (fun u _ => (u : R).val) ?_ ?_ ?_ ?_
    · intro u _
      refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt (u : R)), ?_⟩
      have hc := (ZMod.val_coe_unit_coprime u).of_dvd_right hdiv
      exact hp.coprime_iff_not_dvd.mp hc.symm
    · intro u _ v _ huv
      apply Units.ext
      exact (ZMod.natCast_zmod_val (u : ZMod (p ^ a))).symm.trans
        ((congrArg (Nat.cast : ℕ → R) huv).trans (ZMod.natCast_zmod_val (v : ZMod (p ^ a))))
    · intro i hi
      have hi' := mem_filter.mp hi
      let u : Rˣ := ZMod.unitOfCoprime i (hCoprime i hi'.2)
      refine ⟨u, mem_univ _, ?_⟩
      simpa only [u, ZMod.coe_unitOfCoprime] using ZMod.val_natCast_of_lt (mem_range.mp hi'.1)
    · intro u _
      have hi : ((u : R)⁻¹) = (↑(u⁻¹) : R) :=
        ZMod.inv_eq_of_mul_eq_one _ _ _ (Units.mul_inv u)
      rw [ZMod.natCast_zmod_val, hi]
  rw [← heq]
  exact sum_inverse_sq_units p a hp hp3

/-- The same sum vanishes over any complete collection of residue blocks. -/
theorem sum_inverse_sq_blocks (p a m : ℕ) (hp : p.Prime) (hp3 : 3 < p) (ha : 0 < a) :
    (∑ i ∈ range (m * p ^ a) with ¬ p ∣ i, ((i : ZMod (p ^ a))⁻¹)^2) = 0 := by
  classical
  let R := ZMod (p ^ a)
  have hdiv : p ∣ p ^ a := dvd_pow_self p ha.ne'
  have hq : (↑(p ^ a) : R) = 0 := ZMod.natCast_self _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_filter, sum_range_add]
    have hperiod (i : ℕ) : (if ¬ p ∣ m * p ^ a + i
        then ((↑(m * p ^ a + i) : R)⁻¹)^2 else 0) =
        if ¬ p ∣ i then ((i : R)⁻¹)^2 else 0 := by
      have hd : p ∣ m * p ^ a := dvd_mul_of_dvd_right hdiv m
      have hdvd : p ∣ m * p ^ a + i ↔ p ∣ i := (Nat.dvd_add_iff_right hd).symm
      have hcast : ((m * p ^ a + i : ℕ) : R) = (i : R) := by
        rw [Nat.cast_add, Nat.cast_mul, hq, mul_zero, zero_add]
      rw [hcast]
      by_cases h : p ∣ i
      · rw [if_neg (not_not_intro (hdvd.mpr h)), if_neg (not_not_intro h)]
      · rw [if_pos (fun hh => h (hdvd.mp hh)), if_pos h]
    change (∑ i ∈ range (m * p ^ a), (if ¬ p ∣ i then ((i : R)⁻¹)^2 else 0)) +
      (∑ i ∈ range (p ^ a), (if ¬ p ∣ m * p ^ a + i
        then ((↑(m * p ^ a + i) : R)⁻¹)^2 else 0)) = 0
    simp_rw [hperiod]
    rw [← sum_filter, ← sum_filter, ih, sum_inverse_sq_residues p a hp hp3 ha, add_zero]


open scoped Padic

private theorem natCast_isUnit (p : ℕ) [hp : Fact p.Prime] (i : ℕ) (hi : ¬ p ∣ i) :
    IsUnit (i : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr <|
    PadicInt.norm_natCast_eq_one_iff.mpr <| hp.out.coprime_iff_not_dvd.mpr hi

/-- The reciprocal of a p-unit represented in the p-adic integers. -/
noncomputable def reciprocal (p : ℕ) [Fact p.Prime] (i : ℕ) : ℤ_[p] :=
  if hi : ¬ p ∣ i then ↑((natCast_isUnit p i hi).unit⁻¹) else 0

private theorem nat_mul_reciprocal (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : ¬ p ∣ i) :
    (i : ℤ_[p]) * reciprocal p i = 1 := by
  let u := (natCast_isUnit p i hi).unit
  have hu : (u : ℤ_[p]) = i := IsUnit.unit_spec _
  rw [reciprocal, dif_pos hi]
  change (i : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p]) = 1
  rw [← hu]
  exact Units.mul_inv u

theorem coe_reciprocal (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : ¬ p ∣ i) :
    (reciprocal p i : ℚ_[p]) = (i : ℚ_[p])⁻¹ := by
  have he : (i : ℚ_[p]) * (reciprocal p i : ℚ_[p]) = 1 := by
    simpa only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] using
      congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (nat_mul_reciprocal p i hi)
  exact (inv_eq_of_mul_eq_one_right he).symm

theorem toZModPow_reciprocal (p a : ℕ) [Fact p.Prime] (i : ℕ) (hi : ¬ p ∣ i) :
    PadicInt.toZModPow a (reciprocal p i) = (i : ZMod (p ^ a))⁻¹ := by
  have he : (i : ZMod (p ^ a)) * PadicInt.toZModPow a (reciprocal p i) = 1 := by
    simpa only [map_mul, map_natCast, map_one] using
      congrArg (PadicInt.toZModPow a) (nat_mul_reciprocal p i hi)
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ he).symm

/-- Unit blocks give an actual p-adic divisibility of the inverse-square sum. -/
theorem pow_dvd_reciprocal_sq_blocks (p a m : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) (ha : 0 < a) :
    (p : ℤ_[p]) ^ a ∣ ∑ i ∈ range (m * p ^ a) with ¬ p ∣ i, (reciprocal p i) ^ 2 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sum]
  calc
    _ = ∑ i ∈ range (m * p ^ a) with ¬ p ∣ i, ((i : ZMod (p ^ a))⁻¹)^2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [map_pow, toZModPow_reciprocal p a i (mem_filter.mp hi).2]
    _ = 0 := sum_inverse_sq_blocks p a m hp.out hp3 ha


/-- The product of a unit reciprocal and its reflected reciprocal also
sums to zero modulo the block size. -/
theorem pow_dvd_reciprocal_pair_blocks (p a m : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (ha : 0 < a) :
    let n := m * p ^ a
    (p : ℤ_[p]) ^ a ∣
      ∑ i ∈ range n with ¬ p ∣ i, reciprocal p i * reciprocal p (n - i) := by
  intro n
  let R := ZMod (p ^ a)
  let φ := PadicInt.toZModPow (p := p) a
  have hn : p ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') m
  have hcast : (n : R) = 0 := by
    change ((m * p ^ a : ℕ) : R) = 0
    rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sum]
  calc
    _ = ∑ i ∈ range n with ¬ p ∣ i, -(((i : R)⁻¹)^2) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_filter.mp hi
      have hle := (mem_range.mp hi'.1).le
      have hni : ¬ p ∣ n - i := fun h =>
        hi'.2 ((Nat.dvd_sub_iff_right hle hn).mp h)
      have hneg : ((n - i : ℕ) : R) = -(i : R) := by
        rw [Nat.cast_sub hle, hcast, zero_sub]
      have hunit := ZMod.isUnit_iff_coprime i (p ^ a) |>.mpr
        (((hp.out.coprime_iff_not_dvd.mpr hi'.2).symm).pow_right a)
      have hInv : ((↑(n - i) : R)⁻¹) = -((i : R)⁻¹) := by
        apply ZMod.inv_eq_of_mul_eq_one
        rw [hneg, neg_mul_neg]
        exact ZMod.mul_inv_of_unit _ hunit
      rw [map_mul, toZModPow_reciprocal p a i hi'.2, toZModPow_reciprocal p a (n-i) hni, hInv]
      ring
    _ = 0 := by rw [sum_neg_distrib, sum_inverse_sq_blocks p a m hp.out hp3 ha, neg_zero]


private theorem toZModPow_eq_zero_iff {p r : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZModPow r x = 0 ↔ (p : ℤ_[p]) ^ r ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem nat_pow_dvd_padic {p r n : ℕ} [Fact p.Prime] (h : p ^ r ∣ n) :
    (p : ℤ_[p]) ^ r ∣ (n : ℤ_[p]) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨(m : ℤ_[p]), by exact_mod_cast hm⟩

/-- Remove the p-unit factors in the factorial ratio using reflection
inside the complete unit blocks. -/
theorem pow_dvd_product_reflect (p a b e n k : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (ha : 0 < a) (he : 0 < e) (haeb : a ≤ e + b) (hkn : k ≤ n)
    (hn : p ^ e ∣ n) (hk : p ^ a ∣ k) (hnk : p ^ b ∣ n - k) :
    (p : ℤ_[p]) ^ (e + b + a) ∣
      (∏ i ∈ range k with ¬ p ∣ i, (1 - (n : ℤ_[p]) * reciprocal p i)) - 1 := by
  classical
  let s := (range k).filter (fun i => ¬ p ∣ i)
  let f (i : ℕ) := 1 - (n : ℤ_[p]) * reciprocal p i
  let g (i : ℕ) := reciprocal p i * reciprocal p (k - i)
  let c := (n : ℤ_[p]) * ((n - k : ℕ) : ℤ_[p])
  let P := ∏ i ∈ s, f i
  let r := e + b + a
  let φ := PadicInt.toZModPow (p := p) r
  have hpd : p ∣ k := (dvd_pow_self p ha.ne').trans hk
  have hreflect (i : ℕ) (hi : i ∈ s) : k - i ∈ s := by
    have hi' := mem_filter.mp hi
    have hik := mem_range.mp hi'.1
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have hi0 : i ≠ 0 := fun h => hi'.2 (h ▸ dvd_zero p)
      omega
    · exact fun hd => hi'.2 ((Nat.dvd_sub_iff_right hik.le hpd).mp hd)
  have hfProduct : (∏ i ∈ s, f i) = ∏ i ∈ s, f (k - i) := by
    refine prod_bij (fun i _ => k - i) hreflect ?_ ?_ ?_
    · intro i hi j hj hij
      have hil := mem_range.mp (mem_filter.mp hi).1
      have hjl := mem_range.mp (mem_filter.mp hj).1
      omega
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      exact ⟨k-i, hreflect i hi, by omega⟩
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      rw [show k - (k - i) = i by omega]
  have hPair (i : ℕ) (hi : i ∈ s) : f i * f (k - i) = 1 + c * g i := by
    have hi' := mem_filter.mp hi
    have hik := mem_range.mp hi'.1
    have h1 := nat_mul_reciprocal p i hi'.2
    have h2 := nat_mul_reciprocal p (k-i) (mem_filter.mp (hreflect i hi)).2
    have hcast : ((k - i : ℕ) : ℤ_[p]) + (i : ℤ_[p]) = k := by
      exact_mod_cast Nat.sub_add_cancel hik.le
    have hrec : reciprocal p i + reciprocal p (k - i) = (k : ℤ_[p]) * g i := calc
      _ = reciprocal p i * (((k-i : ℕ) : ℤ_[p]) * reciprocal p (k-i)) +
          ((i : ℤ_[p]) * reciprocal p i) * reciprocal p (k-i) := by rw [h1, h2, mul_one, one_mul]
      _ = (k : ℤ_[p]) * g i := by
        rw [← hcast]
        dsimp [g]
        ring
    have hk' : ((n-k : ℕ) : ℤ_[p]) + (k : ℤ_[p]) = (n : ℤ_[p]) := by
      exact_mod_cast Nat.sub_add_cancel hkn
    dsimp only [f, c]
    calc
      _ = 1 - (n : ℤ_[p]) * (reciprocal p i + reciprocal p (k-i)) +
            (n : ℤ_[p]) ^ 2 * g i := by dsimp [g]; ring
      _ = _ := by rw [hrec, ← hk']; ring
  have hprod : P ^ 2 = ∏ i ∈ s, (1 + c * g i) := calc
    P ^ 2 = (∏ i ∈ s, f i) * ∏ i ∈ s, f (k - i) := by
      rw [← hfProduct, pow_two]
    _ = ∏ i ∈ s, (f i * f (k - i)) := (prod_mul_distrib).symm
    _ = _ := prod_congr rfl hPair
  have hc : (p : ℤ_[p]) ^ (e + b) ∣ c := by
    rw [pow_add]
    exact mul_dvd_mul (nat_pow_dvd_padic hn) (nat_pow_dvd_padic hnk)
  have hx : (φ c) ^ 2 = 0 := by
    rw [← map_pow]
    apply (toZModPow_eq_zero_iff _).mpr
    apply (pow_dvd_pow _ (show r ≤ (e+b)*2 by dsimp [r]; omega)).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hc 2
  have hsum : (p : ℤ_[p]) ^ a ∣ ∑ i ∈ s, g i := by
    obtain ⟨m, hm⟩ := hk
    subst k
    simpa [s, g, mul_comm] using pow_dvd_reciprocal_pair_blocks p a m hp3 ha
  have hlin : φ c * ∑ i ∈ s, φ (g i) = 0 := by
    rw [← map_sum, ← map_mul]
    apply (toZModPow_eq_zero_iff _).mpr
    change (p : ℤ_[p]) ^ (e+b+a) ∣ _
    rw [pow_add]
    exact mul_dvd_mul hc hsum
  have hsq : φ (P ^ 2) = 1 := by
    rw [hprod, map_prod]
    simp only [map_add, map_one, map_mul]
    rw [squareZeroProd s (φ c) (fun i => φ (g i)) hx, hlin, add_zero]
  have hdvd : (p : ℤ_[p]) ^ r ∣ (P - 1) * (P + 1) := by
    apply (toZModPow_eq_zero_iff _).mp
    rw [show (P - 1) * (P + 1) = P ^ 2 - 1 by ring, map_sub, hsq, map_one, sub_self]
  have hunit : IsUnit (P + 1) := by
    by_contra h
    have hh : P + 1 ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal]
      exact h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hh
    have hnZ : (n : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff n p).mpr ((dvd_pow_self p he.ne').trans hn)
    have hP : PadicInt.toZMod P = 1 := by
      simp [P, f, map_prod, hnZ]
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro hz
      exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz))
    exact htwo (by simpa [hP, one_add_one_eq_two] using hh)
  exact hunit.dvd_mul_right.mp hdvd

open Finset OeisA108866

-- The unscaled identity and reflection are adapted from R1 by @marcusbuffett.
private lemma binomialIdentity (n : ℕ) :
    let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
    let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
    S n = ∑ k ∈ range n, summand n (k+1) := by
  intro S summand
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have diff (k : ℕ) : summand (n+1) (k+1) = summand n (k+1) +
        ((n+1).choose (k+1):ℚ) / (n+1:ℚ) := by
      have h : (n+1:ℚ) * (n.choose k : ℚ) =
          ((n+1).choose (k+1) : ℚ) * (k+1:ℚ) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
      unfold summand
      rw [Nat.choose_succ_succ']
      push_cast
      rw [Nat.choose_succ_succ'] at h
      push_cast at h
      field_simp
      linarith
    have hsum : (∑ k ∈ range n, ((n+1).choose (k+1):ℚ)) + 2 = 2^(n+1) := by
      have h := Nat.sum_range_choose (n+1)
      rw [sum_range_succ', sum_range_succ] at h
      simp at h
      exact_mod_cast (by omega : (∑ k ∈ range n, (n+1).choose (k+1)) + 2 = 2^(n+1))
    rw [show S (n+1) = S n + (2:ℚ)^(n+1)/(n+1:ℚ) by simp [S, sum_range_succ]]
    rw [ih, sum_range_succ]
    simp_rw [diff]
    rw [sum_add_distrib, ← sum_div]
    simp [summand, Nat.choose_self]
    field_simp
    linarith

private lemma unpaired {n : ℕ} (hn : 0 < n) :
    let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
    ratExpression n = ∑ k ∈ range (n-1), summand n (k+1) := by
  intro summand
  let S (n : ℕ) : ℚ := ∑ k ∈ range n, (2:ℚ)^(k+1) / (k+1:ℚ)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (if m+1 > 0 then (-2:ℚ)/(m+1:ℕ) + S (m+1) else 0) = _
  rw [if_pos (by omega)]
  have hb : S (m+1) = ∑ k ∈ range (m+1), summand (m+1) (k+1) := binomialIdentity _
  rw [hb, sum_range_succ]
  simp [summand]
  ring

private lemma pairing {n : ℕ} (hn : 0 < n) :
    let paired (n k : ℕ) : ℚ := (1+(n.choose k:ℚ)) / ((k:ℚ) * ((n-k:ℕ):ℚ))
    2 * ratExpression n = (n:ℚ) * ∑ j ∈ range (n-1), paired n (j+1) := by
  intro paired
  let summand (n k : ℕ) : ℚ := (1 + (n.choose k : ℚ)) / (k:ℚ)
  rw [two_mul, unpaired hn]
  conv_lhs => rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have sk : n - 1 - 1 - j + 1 = n - (j+1) := by omega
  rw [sk]
  dsimp only [summand,paired]
  rw [Nat.choose_symm (by omega : j+1 ≤ n)]
  have e : ((n-(j+1):ℕ):ℚ) = (n:ℚ) - (j+1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hne : ((n-(j+1):ℕ):ℚ) ≠ 0 := by exact_mod_cast (by omega : n-(j+1) ≠ 0)
  push_cast
  field_simp
  rw [e]
  ring

/-- Exact binomial reflection for the rational expression multiplied by its index. -/
theorem weighted_reflection {n : ℕ} (hn : 0 < n) :
    (n : ℚ) * ratExpression n =
      ∑ j ∈ range (n - 1),
        ((n : ℚ) ^ 2 / (2 * (j + 1 : ℚ) * ((n - (j + 1) : ℕ) : ℚ))) *
          (1 + (n.choose (j + 1) : ℚ)) := by
  have h := pairing hn
  have hR : (n : ℚ) * ratExpression n =
      ((n : ℚ) ^ 2 / 2) * ∑ j ∈ range (n - 1),
        (1 + (n.choose (j + 1) : ℚ)) / ((↑(j + 1) : ℚ) * ((n - (j + 1) : ℕ) : ℚ)) := by
    dsimp at h
    linear_combination ((n : ℚ) / 2) * h
  rw [hR, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjlt := mem_range.mp hj
  have hj' : ((n - (j + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - (j + 1) ≠ 0)
  push_cast
  field_simp

-- The zero index carries n/k, so the divisible indices can be reindexed
-- by the entire smaller range, including 0.
private noncomputable def binomialFactor (n k i : ℕ) : ℚ :=
  if i = 0 then (n : ℚ) / k else ((n - i : ℕ) : ℚ) / i

private theorem binomialFactor_prod (n k : ℕ) (hk : 0 < k) :
    ∏ i ∈ range k, binomialFactor n k i = (n.choose k : ℚ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [prod_range_succ', show binomialFactor n (l+1) 0 = (n : ℚ) / (l+1 : ℕ) by
    simp [binomialFactor]]
  simp_rw [binomialFactor, Nat.succ_ne_zero, if_false]
  rw [prod_div_distrib]
  have hnum : (∏ i ∈ range l, ((n - (i+1) : ℕ) : ℚ)) * (n : ℚ) =
      (n.descFactorial (l+1) : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, prod_range_succ']
    simp
  have hden : ∏ i ∈ range l, ((i+1 : ℕ) : ℚ) = (l.factorial : ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  rw [hden]
  have hr : (n.choose (l+1) : ℚ) * ((l+1).factorial : ℚ) = (n.descFactorial (l+1) : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
  have hl : (l.factorial : ℚ) ≠ 0 := by positivity
  push_cast at *
  field_simp
  rw [Nat.factorial_succ, Nat.cast_mul] at hr
  push_cast at hr
  linear_combination hnum - hr

/-- Multiples of a positive integer in a full range, including zero. -/
private theorem prod_multiples_range {M : Type*} [CommMonoid M] {p k : ℕ}
    (hp : 0 < p) (g : ℕ → M) :
    (∏ i ∈ range (p*k) with p ∣ i, g i) = ∏ j ∈ range k, g (p*j) := by
  classical
  symm
  refine prod_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp),
      dvd_mul_right p j⟩
  · intro j _ l _ h
    exact (Nat.mul_left_cancel_iff hp).mp h
  · intro i hi
    obtain ⟨hi', j, rfl⟩ := mem_filter.mp hi
    exact ⟨j, mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp hi')), rfl⟩
  · intros
    rfl

private theorem card_nonmultiples (p k : ℕ) (hp : 0 < p) :
    ((range (p*k)).filter (fun i => ¬p ∣ i)).card = (p-1)*k := by
  have hcnt : ((range (p*k)).filter (fun i => p ∣ i)).card = k := by
    have heq : (range (p*k)).filter (fun i => p ∣ i) = (range k).image (fun j => p*j) := by
      ext j
      constructor
      · rintro hj
        obtain ⟨hj', t, rfl⟩ := mem_filter.mp hj
        exact mem_image.mpr ⟨t, mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp hj')), rfl⟩
      · intro hj
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp).mpr (mem_range.mp ht)),
          dvd_mul_right _ _⟩
    rw [heq, card_image_of_injective _ (fun _ _ h => (Nat.mul_left_cancel_iff hp).mp h), card_range]
  have hc := Finset.card_filter_add_card_filter_not (s := range (p*k)) (fun i => p ∣ i)
  rw [hcnt, card_range] at hc
  rw [Nat.sub_mul, one_mul]
  omega

/-- Exact rational binomial ratio across simultaneous division by an odd prime. -/
theorem binomial_factorization (p n k : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hk : 0 < k)
    (hkn : k ≤ n) (hdn : p ∣ n) (hdk : p ∣ k) :
    (n.choose k : ℚ) = ((n/p).choose (k/p) : ℚ) *
      ∏ i ∈ range k with ¬p ∣ i, (1 - (n : ℚ) / i) := by
  obtain ⟨v,rfl⟩ := hdn
  obtain ⟨w,rfl⟩ := hdk
  have hw : 0 < w := by by_contra! hw; simp [Nat.eq_zero_of_le_zero hw] at hk
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos, ← binomialFactor_prod _ _ hk,
    ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i), prod_multiples_range hp.pos]
  have hF (j : ℕ) (hj : j ∈ range w) : binomialFactor (p*v) (p*w) (p*j) =
      binomialFactor v w j := by
    rw [binomialFactor, binomialFactor]
    by_cases hj0 : j = 0
    · subst j
      simp only [mul_zero, if_true, Nat.cast_mul]
      have hwq : (w : ℚ) ≠ 0 := by positivity
      field_simp
    · rw [if_neg (mul_ne_zero hp.ne_zero hj0), if_neg hj0, ← Nat.mul_sub]
      push_cast
      have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj0
      field_simp
  rw [prod_congr rfl hF, binomialFactor_prod v w hw]
  congr 1
  have hU (i : ℕ) (hi : i ∈ (range (p*w)).filter (fun i => ¬p ∣ i)) :
      binomialFactor (p*v) (p*w) i = (-1 : ℚ) * (1 - (p*v : ℕ) / i) := by
    have hi' := mem_filter.mp hi
    have hi0 : i ≠ 0 := fun e => hi'.2 (e ▸ dvd_zero p)
    have hil : i ≤ p*v := (mem_range.mp hi'.1).le.trans hkn
    rw [binomialFactor, if_neg hi0, Nat.cast_sub hil]
    have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast hi0
    field_simp
    ring
  rw [prod_congr rfl hU, prod_mul_distrib, prod_const, card_nonmultiples _ _ hp.pos]
  have he : Even ((p-1)*w) := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    have hpe : Even (p-1) := ⟨t, by omega⟩
    exact hpe.mul_right w
  rw [he.neg_pow, one_pow, one_mul]


private def ValAtLeast (p : ℕ) [Fact p.Prime] (r : ℤ) (x : ℚ_[p]) : Prop :=
  x = 0 ∨ r ≤ Padic.valuation x

private theorem valAtLeast_mono {p : ℕ} [Fact p.Prime] {r s : ℤ} {x : ℚ_[p]}
    (hrs : r ≤ s) (hx : ValAtLeast p s x) : ValAtLeast p r x :=
  hx.imp_right (hrs.trans ·)

private theorem valAtLeast_add {p : ℕ} [Fact p.Prime] {r : ℤ} {x y : ℚ_[p]}
    (hx : ValAtLeast p r x) (hy : ValAtLeast p r y) : ValAtLeast p r (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (Padic.le_valuation_add h))

private theorem valAtLeast_mul {p : ℕ} [Fact p.Prime] {r s : ℤ} {x y : ℚ_[p]}
    (hx : ValAtLeast p r x) (hy : ValAtLeast p s y) : ValAtLeast p (r+s) (x*y) := by
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  by_cases hy0 : y = 0
  · exact Or.inl (by simp [hy0])
  exact Or.inr ((add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)).trans_eq
    (Padic.valuation_mul hx0 hy0).symm)

private theorem valAtLeast_sum {p : ℕ} [Fact p.Prime] {r : ℤ} {ι : Type*}
    (s : Finset ι) (x : ι → ℚ_[p]) (h : ∀ i ∈ s, ValAtLeast p r (x i)) :
    ValAtLeast p r (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl sum_empty
  | insert i t hi ih =>
    rw [sum_insert hi]
    exact valAtLeast_add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem valAtLeast_int {p r : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ r ∣ x) : ValAtLeast p r (x : ℚ_[p]) := by
  by_cases hz : x = 0
  · exact Or.inl (by simp [hz])
  have hr := (PadicInt.mem_span_pow_iff_le_valuation x hz r).mp
    ((Ideal.mem_span_singleton).mpr hx)
  right
  rw [PadicInt.valuation_coe]
  exact_mod_cast hr

private theorem val_two {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    Padic.valuation (2 : ℚ_[p]) = 0 := by
  rw [Padic.valuation_ofNat, padicValNat.eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp), Nat.cast_zero]

private theorem valAtLeast_div_nat {p : ℕ} [Fact p.Prime] {r : ℤ} {x : ℚ_[p]} (k : ℕ)
    (h : ValAtLeast p r x) : ValAtLeast p (r - (padicValNat p k : ℤ)) (x / k) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact valAtLeast_mul h (Or.inr (by rw [Padic.valuation_inv, Padic.valuation_natCast]))

private theorem valAtLeast_div_two {p : ℕ} [Fact p.Prime] {r : ℤ} {x : ℚ_[p]}
    (hp : 2 < p) (h : ValAtLeast p r x) : ValAtLeast p r (x / 2) := by
  rw [div_eq_mul_inv, ← add_zero r]
  exact valAtLeast_mul h (Or.inr (by rw [Padic.valuation_inv, val_two hp, neg_zero]))

private theorem valAtLeast_congr {p : ℕ} [Fact p.Prime] {r s : ℤ} {x : ℚ_[p]} (h : r = s) :
    ValAtLeast p r x ↔ ValAtLeast p s x := by rw [h]


-- The following valuation bound is the index-shifted form used by @alecdibble in #114133.
private theorem choose_val_bound {p n k : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (hkn : k ≤ n) :
    padicValNat p n ≤ padicValNat p (n.choose k) + padicValNat p k := by
  let m := n-1
  let i := k-1
  have hm : m+1 = n := by dsimp [m]; omega
  have hi : i+1 = k := by dsimp [i]; omega
  have him : i ≤ m := by dsimp [i,m]; omega
  have h := Nat.add_one_mul_choose_eq m i
  rw [hm,hi] at h
  have h₁ : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have h₂ : m.choose i ≠ 0 := (Nat.choose_pos him).ne'
  have hh := congrArg (padicValNat p) h
  rw [padicValNat.mul (by omega) h₂, padicValNat.mul h₁ hk.ne'] at hh
  omega

private theorem val_ge_choose_divided {p n k : ℕ} [hp : Fact p.Prime]
    (hk : 0 < k) (hkn : k ≤ n) (hdn : p ∣ n) (hdk : p ∣ k) :
    ValAtLeast p ((padicValNat p n : ℤ) - padicValNat p k)
      (((n/p).choose (k/p) : ℕ) : ℚ_[p]) := by
  have hK : 0 < k/p := Nat.div_pos (Nat.le_of_dvd hk hdk) hp.out.pos
  have hKN : k/p ≤ n/p := Nat.div_le_div_right hkn
  have C := choose_val_bound (p:=p) hK hKN
  have ha := one_le_padicValNat_of_dvd hk.ne' hdk
  have he := one_le_padicValNat_of_dvd (by omega : n ≠ 0) hdn
  rw [padicValNat.div_of_dvd hdn, padicValNat.div_of_dvd hdk, padicValNat_self] at C
  right
  rw [Padic.valuation_natCast]
  omega

private theorem binomial_diff_bound {p n k : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 < p) (hk : 0 < k) (hkn : k < n) (hdn : p ∣ n) (hdk : p ∣ k)
    (ha : padicValNat p k ≤ padicValNat p n) :
    ValAtLeast p ((2 * padicValNat p n : ℤ) + padicValNat p (n-k))
      ((n.choose k : ℚ_[p]) - (((n/p).choose (k/p) : ℕ) : ℚ_[p])) := by
  let e := padicValNat p n
  let a := padicValNat p k
  let b := padicValNat p (n-k)
  let P := ∏ i ∈ range k with ¬p ∣ i, (1 - (n : ℤ_[p]) * reciprocal p i)
  have he0 : 0 < e := one_le_padicValNat_of_dvd (by omega : n ≠ 0) hdn
  have ha0 : 0 < a := one_le_padicValNat_of_dvd hk.ne' hdk
  have hdiv : (p : ℤ_[p]) ^ (e+b+a) ∣ P - 1 :=
    pow_dvd_product_reflect p a b e n k hp3 ha0 he0 (by dsimp [a,e,b] at *; omega)
      hkn.le pow_padicValNat_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  have hP := valAtLeast_int hdiv
  have hP' : ValAtLeast p (↑(e+b+a)) ((P : ℚ_[p])-1) := by
    simpa only [PadicInt.coe_sub, PadicInt.coe_one] using hP
  have hfactor : (n.choose k : ℚ_[p]) = (((n/p).choose (k/p) : ℕ) : ℚ_[p]) * (P : ℚ_[p]) := by
    have h := congrArg (Rat.castHom ℚ_[p]) (binomial_factorization p n k hp.out (by omega) hk hkn.le hdn hdk)
    change (((n.choose k : ℕ) : ℚ) : ℚ_[p]) =
      (((( (n/p).choose (k/p) : ℕ) : ℚ) *
        ∏ i ∈ range k with ¬p ∣ i, (1 - (n : ℚ) / i) : ℚ) : ℚ_[p]) at h
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_prod] at h
    rw [h]
    congr 1
    change _ = PadicInt.Coe.ringHom (p:=p) (∏ i ∈ range k with ¬p ∣ i,
      (1 - (n : ℤ_[p]) * reciprocal p i))
    rw [map_prod]
    refine prod_congr rfl fun i hi => ?_
    change (((1 - (n : ℚ) / i : ℚ) : ℚ_[p])) =
      ((1 - (n : ℤ_[p]) * reciprocal p i : ℤ_[p]) : ℚ_[p])
    simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
      PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_natCast,
      coe_reciprocal p i (mem_filter.mp hi).2, div_eq_mul_inv]
  rw [hfactor, ← mul_sub_one]
  apply valAtLeast_mono _ (valAtLeast_mul (val_ge_choose_divided hk hkn.le hdn hdk) hP')
  simp only [Nat.cast_add]
  dsimp [e,a,b]
  omega


private noncomputable def weight (p : ℕ) [Fact p.Prime] (n k : ℕ) : ℚ_[p] :=
  (n : ℚ_[p]) ^ 2 / 2 / k / ((n - k : ℕ) : ℚ_[p])

private noncomputable def term (p : ℕ) [Fact p.Prime] (n k : ℕ) : ℚ_[p] :=
  weight p n k * (1 + (n.choose k : ℚ_[p]))

private theorem scale_valAtLeast {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ValAtLeast p (2 * padicValNat p n : ℤ) ((n : ℚ_[p]) ^ 2 / 2) := by
  apply valAtLeast_div_two hp2
  right
  rw [Padic.valuation_pow, Padic.valuation_natCast]
  rfl

private theorem weight_valAtLeast {p n k : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ValAtLeast p
      ((2 * padicValNat p n : ℤ) - padicValNat p k - padicValNat p (n-k))
      (weight p n k) :=
  valAtLeast_div_nat _ (valAtLeast_div_nat _ (scale_valAtLeast hp2))

private theorem weight_reflect {p n k : ℕ} [Fact p.Prime] (hk : k ≤ n) :
    weight p n (n-k) = weight p n k := by
  dsimp [weight]
  rw [Nat.sub_sub_self hk]
  simp only [div_eq_mul_inv]
  ring

private theorem weight_scale {p n k : ℕ} [hp : Fact p.Prime]
    (hn : p ∣ n) (hk : p ∣ k) :
    weight p n k = weight p (n/p) (k/p) := by
  obtain ⟨m,rfl⟩ := hn
  obtain ⟨j,rfl⟩ := hk
  rw [Nat.mul_div_cancel_left _ hp.out.pos, Nat.mul_div_cancel_left _ hp.out.pos]
  simp only [weight, ← Nat.mul_sub, Nat.cast_mul]
  have hpn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  by_cases hj : j = 0
  · simp [hj]
  by_cases hdiff : m-j = 0
  · simp [hdiff]
  have hj' : (j : ℚ_[p]) ≠ 0 := by exact_mod_cast hj
  have hd' : ((m-j : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hdiff
  field_simp

private theorem either_valuation_le {p n k : ℕ} [Fact p.Prime] (hk : k ≤ n) (hn : n ≠ 0) :
    padicValNat p k ≤ padicValNat p n ∨ padicValNat p (n-k) ≤ padicValNat p n := by
  by_contra! h
  refine (pow_succ_padicValNat_not_dvd (p:=p) hn) ?_
  have hdiv₁ : p ^ (padicValNat p n + 1) ∣ k :=
    (pow_dvd_pow p h.1).trans pow_padicValNat_dvd
  have hdiv₂ : p ^ (padicValNat p n + 1) ∣ n-k :=
    (pow_dvd_pow p h.2).trans pow_padicValNat_dvd
  simpa [Nat.sub_add_cancel hk] using dvd_add hdiv₂ hdiv₁

private theorem div_nat_sub_exact {p n k : ℕ} [hp : Fact p.Prime] (hn : p ∣ n) (hk : p ∣ k) :
    (n-k)/p = n/p-k/p := by
  obtain ⟨m,rfl⟩ := hn
  obtain ⟨j,rfl⟩ := hk
  rw [← Nat.mul_sub]
  simp [hp.out.pos]

private theorem weighted_divisible_term {p n k : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 < p) (hk : k < n) (hn : p ∣ n) (hpk : p ∣ k) :
    ValAtLeast p (3 * padicValNat p n : ℤ)
      (term p n k - term p (n/p) (k/p)) := by
  by_cases hk0 : k = 0
  · subst k
    exact Or.inl (by simp [term,weight])
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hr : term p n k - term p (n/p) (k/p) =
      weight p n k * ((n.choose k : ℚ_[p]) - ((n/p).choose (k/p) : ℚ_[p])) := by
    dsimp [term]
    rw [← weight_scale hn hpk]
    ring
  rw [hr]
  have hAux (j : ℕ) (hj : 0 < j) (hjn : j < n) (hjp : p ∣ j)
      (hval : padicValNat p j ≤ padicValNat p n) :
      ValAtLeast p (3 * padicValNat p n : ℤ)
        (weight p n j * ((n.choose j : ℚ_[p]) - ((n/p).choose (j/p) : ℚ_[p]))) := by
    refine valAtLeast_mono ?_ (valAtLeast_mul (weight_valAtLeast (by omega))
      (binomial_diff_bound hp3 hj hjn hn hjp hval))
    omega
  rcases either_valuation_le (p:=p) hk.le (by omega : n ≠ 0) with ha | hb
  · exact hAux k hkpos hk hpk ha
  · have hknp : p ∣ n-k := Nat.dvd_sub hn hpk
    have hchoose : n.choose (n-k) = n.choose k := Nat.choose_symm hk.le
    have hchoose' : (n/p).choose ((n-k)/p) = (n/p).choose (k/p) := by
      rw [div_nat_sub_exact hn hpk, Nat.choose_symm (Nat.div_le_div_right hk.le)]
    rw [← hchoose, ← hchoose', ← weight_reflect hk.le]
    exact hAux (n-k) (by omega) (by omega) hknp hb

private theorem weighted_unit_sum {p n : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 < p) (hn : 0 < n) (hpn : p ∣ n) :
    ValAtLeast p (3 * padicValNat p n : ℤ)
      (∑ k ∈ range n with ¬ p ∣ k, term p n k) := by
  let e := padicValNat p n
  let s := (range n).filter (fun k => ¬ p ∣ k)
  let q (k : ℕ) := reciprocal p k * reciprocal p (n-k)
  let H := ∑ k ∈ s, q k
  let B := ∑ k ∈ s, (q k : ℚ_[p]) * (n.choose k : ℚ_[p])
  have he : 0 < e := one_le_padicValNat_of_dvd hn.ne' hpn
  have hH : (p : ℤ_[p]) ^ e ∣ H := by
    have hd : p ^ e ∣ n := pow_padicValNat_dvd
    obtain ⟨m,hm⟩ := hd
    change (p : ℤ_[p]) ^ e ∣
      ∑ k ∈ range n with ¬p ∣ k, reciprocal p k * reciprocal p (n-k)
    rw [hm, mul_comm (p^e) m]
    exact pow_dvd_reciprocal_pair_blocks p e m hp3 he
  have hB : ValAtLeast p e B := by
    refine valAtLeast_sum s _ fun k hk => ?_
    have hk' := mem_filter.mp hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hh => hk'.2 (hh ▸ dvd_zero p))
    have hkv := choose_val_bound (p:=p) hk0 (mem_range.mp hk'.1).le
    rw [padicValNat.eq_zero_of_not_dvd hk'.2, add_zero] at hkv
    have hv : ValAtLeast p (e : ℤ) (n.choose k : ℚ_[p]) := by
      right
      rw [Padic.valuation_natCast]
      exact_mod_cast hkv
    have hq : ValAtLeast p (0 : ℤ) (q k : ℚ_[p]) := by simpa using valAtLeast_int (r:=0) (by simp : (p : ℤ_[p]) ^ 0 ∣ q k)
    simpa only [zero_add] using valAtLeast_mul hq hv
  have hEq : (∑ k ∈ s, term p n k) = (n : ℚ_[p])^2 / 2 * ((H : ℚ_[p]) + B) := by
    dsimp only [H,B]
    rw [PadicInt.coe_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_filter.mp hk
    have hkN := mem_range.mp hk'.1
    have hnk : ¬ p ∣ n-k := fun hh => hk'.2 ((Nat.dvd_sub_iff_right hkN.le hpn).mp hh)
    simp only [term, weight, q, PadicInt.coe_mul, coe_reciprocal p k hk'.2,
      coe_reciprocal p (n-k) hnk, div_eq_mul_inv]
    ring
  rw [hEq]
  apply valAtLeast_mono _ (valAtLeast_mul (scale_valAtLeast (by omega)) (valAtLeast_add (valAtLeast_int hH) hB))
  dsimp only [e]
  omega


private theorem scaled_sum {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    (n : ℚ_[p]) * (ratExpression n : ℚ_[p]) = ∑ k ∈ range n, term p n k := by
  have h := congrArg (Rat.castHom ℚ_[p]) (weighted_reflection hn)
  have h' : (n : ℚ_[p]) * (ratExpression n : ℚ_[p]) =
      ∑ j ∈ range (n-1),
        ((n : ℚ_[p]) ^ 2 / (2 * (j + 1 : ℚ_[p]) * ((n - (j + 1) : ℕ) : ℚ_[p]))) *
          (1 + (n.choose (j+1) : ℚ_[p])) := by
    simpa only [map_mul, map_natCast, map_sum, map_pow, map_div₀, map_ofNat,
      map_add, map_one, Rat.coe_castHom] using h
  have h0 : term p n 0 = 0 := by simp [term, weight]
  have hsz : (n-1)+1 = n := by omega
  calc
    _ = _ := h'
    _ = ∑ j ∈ range (n-1), term p n (j+1) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [term, weight, Nat.cast_add, Nat.cast_one, div_div, mul_assoc]
    _ = _ := by
      have hshift := sum_range_succ' (term p n) (n - 1)
      rw [hsz, h0, add_zero] at hshift
      exact hshift.symm

private theorem sum_multiples_range (p n : ℕ) [hp : Fact p.Prime] (hpn : p ∣ n)
    (f : ℕ → ℚ_[p]) :
    (∑ k ∈ range n with p ∣ k, f k) = ∑ j ∈ range (n/p), f (p*j) := by
  have h := prod_multiples_range (p:=p) (k:=n/p) hp.out.pos
    (fun i => Multiplicative.ofAdd (f i))
  rw [Nat.mul_div_cancel' hpn] at h
  simpa using congrArg Multiplicative.toAdd h

private theorem valuation_recurrence_padic (p n : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (hn : 0 < n) (hpn : p ∣ n) :
    ValAtLeast p (3 * padicValNat p n : ℤ)
      ((n : ℚ_[p]) * (ratExpression n : ℚ_[p]) -
        ((n/p : ℕ) : ℚ_[p]) * (ratExpression (n/p) : ℚ_[p])) := by
  have hnp : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.out.pos
  rw [scaled_sum hn, scaled_sum hnp]
  have hscale : (∑ k ∈ range n with p ∣ k, term p (n/p) (k/p)) =
      ∑ j ∈ range (n/p), term p (n/p) j := by
    rw [sum_multiples_range p n hpn]
    simp [hp.out.pos]
  rw [← hscale, ← Finset.sum_filter_add_sum_filter_not (range n) (fun k => p ∣ k) (term p n)]
  have hr : ((∑ k ∈ range n with p ∣ k, term p n k) +
            (∑ k ∈ range n with ¬p ∣ k, term p n k)) -
            (∑ k ∈ range n with p ∣ k, term p (n/p) (k/p)) =
      (∑ k ∈ range n with p ∣ k, (term p n k - term p (n/p) (k/p))) +
            (∑ k ∈ range n with ¬p ∣ k, term p n k) := by
    rw [sum_sub_distrib]
    ring
  rw [hr]
  refine valAtLeast_add (valAtLeast_sum _ _ ?_) (weighted_unit_sum hp3 hn hpn)
  intro k hk
  have hk' := mem_filter.mp hk
  exact weighted_divisible_term hp3 (mem_range.mp hk'.1) hpn hk'.2

/-- The normalized weighted harmonic sum is stable modulo p^(3vₚ(n))
when a prime p > 3 is removed from the index. -/
theorem valuation_recurrence (p n : ℕ) [Fact p.Prime] (hp3 : 3 < p) (hn : 0 < n)
    (hpn : p ∣ n) :
    let d := (n : ℚ) * ratExpression n - ((n/p : ℕ) : ℚ) * ratExpression (n/p)
    d = 0 ∨ (3 * padicValNat p n : ℤ) ≤ padicValRat p d := by
  intro d
  have h := valuation_recurrence_padic p n hp3 hn hpn
  have hd : (d : ℚ_[p]) =
      (n : ℚ_[p]) * (ratExpression n : ℚ_[p]) -
        ((n/p : ℕ) : ℚ_[p]) * (ratExpression (n/p) : ℚ_[p]) := by
    dsimp [d]
    push_cast
    rfl
  rw [← hd] at h
  rcases h with hz | hv
  · exact Or.inl (by exact_mod_cast hz)
  · exact Or.inr (by simpa only [Padic.valuation_ratCast] using hv)


private noncomputable def scaled (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  (n : ℚ_[p]) * (ratExpression n : ℚ_[p])

private theorem valAtLeast_neg {p : ℕ} [Fact p.Prime] {r : ℤ} {x : ℚ_[p]}
    (h : ValAtLeast p r x) : ValAtLeast p r (-x) := by
  rw [← neg_one_mul, ← zero_add r]
  apply valAtLeast_mul _ h
  right
  rw [show (-1 : ℚ_[p]) = ((-1 : ℤ) : ℚ_[p]) by simp, Padic.valuation_intCast]
  simp [padicValInt]

private theorem power_difference (p m c b : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (hm : 0 < m) :
    ValAtLeast p (3 * (c+1) : ℤ)
      (scaled p (m * p^(c+b)) - scaled p (m * p^c)) := by
  induction b with
  | zero => exact Or.inl (by simp)
  | succ b ih =>
    let n := m * p^(c+b+1)
    have hn : 0 < n := Nat.mul_pos hm (pow_pos hp.out.pos _)
    have hpN : p ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hPow : p^(c+b+1) ∣ n := dvd_mul_left _ _
    have hiv : c+b+1 ≤ padicValNat p n := (padicValNat_dvd_iff_le hn.ne').mp hPow
    have hdiv : n/p = m*p^(c+b) := by
      unfold n
      rw [pow_succ, ← mul_assoc]
      simp [hp.out.pos]
    have h : ValAtLeast p (3 * (c+1) : ℤ)
        (scaled p n - scaled p (n/p)) :=
      valAtLeast_mono (by omega) (valuation_recurrence_padic p n hp3 hn hpN)
    rw [hdiv] at h
    simpa only [sub_add_sub_cancel, n, Nat.add_succ] using valAtLeast_add h ih

private lemma val_num_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) {e : ℕ} (he : 0 < e) : p^e ∣ x.num.natAbs ↔ (e:ℤ) ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
  by_cases hden : p ∣ x.den
  · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
      ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
    rw [padicValNat.eq_zero_of_not_dvd hu]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hden]
    omega


private theorem valAtLeast_rat_num_iff {p r : ℕ} [Fact p.Prime] (hr : 0 < r) (x : ℚ) :
    ValAtLeast p (r : ℤ) (x : ℚ_[p]) ↔ p^r ∣ x.num.natAbs := by
  by_cases hx : x = 0
  · simp [hx, ValAtLeast]
  have hx' : (x : ℚ_[p]) ≠ 0 := by exact_mod_cast hx
  simp only [ValAtLeast, hx', false_or, Padic.valuation_ratCast]
  exact (val_num_iff hx hr).symm

private theorem earlier_scaled_of_passing (p m c b : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (hm : 0 < m) (hb : 0 < b)
    (hpass : p^(2*(c+b)) ∣ (ratExpression (m*p^(c+b))).num.natAbs) :
    ValAtLeast p (3*(c+1) : ℤ) (scaled p (m*p^c)) := by
  let n := m*p^(c+b)
  have hn : 0 < n := Nat.mul_pos hm (pow_pos hp.out.pos _)
  have hd : p^(c+b) ∣ n := dvd_mul_left _ _
  have hv : c+b ≤ padicValNat p n := (padicValNat_dvd_iff_le hn.ne').mp hd
  have hvn : ValAtLeast p ((c+b:ℕ) : ℤ) (n : ℚ_[p]) := by
    right
    rw [Padic.valuation_natCast]
    exact_mod_cast hv
  have hFx := (valAtLeast_rat_num_iff (p:=p) (by omega : 0 < 2*(c+b)) (ratExpression n)).mpr hpass
  have hS : ValAtLeast p (3*(c+1) : ℤ) (scaled p n) :=
    valAtLeast_mono (by push_cast; omega) (valAtLeast_mul hvn hFx)
  have hD := valAtLeast_neg (power_difference p m c b hp3 hm)
  convert valAtLeast_add hS hD using 1
  change _ = scaled p n + -(scaled p n - scaled p (m*p^c))
  ring

/-- A passing local test at p forces the cube cofactor test, even when
the cofactor is greater than p. -/
theorem cofactor_obstruction (p m e : ℕ) [Fact p.Prime] (hp3 : 3 < p)
    (hm : 0 < m) (hpm : ¬ p ∣ m) (he : 0 < e)
    (h : p^(2*e) ∣ (ratExpression (m*p^e)).num.natAbs) :
    p^3 ∣ (ratExpression m).num.natAbs := by
  have hh := earlier_scaled_of_passing p m 0 e hp3 hm he (by simpa using h)
  have hS : ValAtLeast p (3 : ℤ) (scaled p m) := by simpa using hh
  have hF := valAtLeast_div_nat m hS
  rw [padicValNat.eq_zero_of_not_dvd hpm, Nat.cast_zero, sub_zero] at hF
  have hmQ : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm.ne'
  have hEq : scaled p m / m = (ratExpression m : ℚ_[p]) := by
    unfold scaled
    field_simp
  rw [hEq] at hF
  exact (valAtLeast_rat_num_iff (by decide : 0 < 3) _).mp hF

/-- For a proper prime power to pass, the weighted numerator at the
base prime must be divisible by its fifth power. -/
theorem prime_power_obstruction (p e : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) (he : 2 ≤ e)
    (h : p^(2*e) ∣ (ratExpression (p^e)).num.natAbs) :
    p^5 ∣ (ratExpression p).num.natAbs := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ e)
  have hb0 : 0 < b := by omega
  have hh := earlier_scaled_of_passing p 1 1 b hp3 (by decide) hb0 (by simpa [← hb] using h)
  have hS : ValAtLeast p (6 : ℤ) (scaled p p) := by simpa using hh
  have hv := valAtLeast_div_nat p hS
  rw [padicValNat_self, Nat.cast_one, show (6 : ℤ) - 1 = 5 by decide] at hv
  have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hEq : scaled p p / p = (ratExpression p : ℚ_[p]) := by
    unfold scaled
    field_simp
  rw [hEq] at hv
  exact (valAtLeast_rat_num_iff (by decide : 0 < 5) _).mp hv


/-- Removing one factor p tests the entire required local precision.
The exponent of p in the original index is e+1. -/
theorem local_test_iff_previous (p m e : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    p^(2*(e+1)) ∣ (ratExpression (m*p^(e+1))).num.natAbs ↔
      p^(3*(e+1)) ∣ (((m*p^e : ℕ) : ℚ) * ratExpression (m*p^e)).num.natAbs := by
  let n := m*p^(e+1)
  let l := m*p^e
  let q := (l : ℚ) * ratExpression l
  have hq : (q : ℚ_[p]) = scaled p l := by
    simp [q, scaled]
  constructor
  · intro h
    have hV := earlier_scaled_of_passing p m e 1 hp3 hm (by decide) h
    apply (valAtLeast_rat_num_iff (p:=p) (by omega : 0 < 3*(e+1)) q).mp
    rw [hq]
    exact_mod_cast hV
  · intro h
    have hV := (valAtLeast_rat_num_iff (p:=p) (by omega : 0 < 3*(e+1)) q).mpr h
    rw [hq] at hV
    push_cast at hV
    have hD := power_difference p m e 1 hp3 hm
    have hSum := valAtLeast_add hD hV
    have hBig : ValAtLeast p (3*(e+1) : ℤ) (scaled p n) := by
      simpa only [sub_add_cancel, n, l] using hSum
    have hvn : padicValNat p n = e+1 := by
      unfold n
      rw [padicValNat.mul hm.ne' (pow_ne_zero _ hp.out.ne_zero),
        padicValNat.pow, padicValNat_self, padicValNat.eq_zero_of_not_dvd hpm, mul_one, zero_add]
    have hn0 : (n : ℚ_[p]) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hm (pow_pos hp.out.pos (e+1))).ne'
    have hF := valAtLeast_div_nat n hBig
    rw [hvn] at hF
    have heq : scaled p n / n = (ratExpression n : ℚ_[p]) := by
      unfold scaled
      field_simp
    rw [heq] at hF
    apply (valAtLeast_rat_num_iff (p:=p) (by omega : 0 < 2*(e+1)) (ratExpression n)).mp
    apply valAtLeast_mono _ hF
    push_cast
    omega

end A108866Core

#print axioms A108866Core.squareZeroProd
#print axioms A108866Core.sum_inverse_sq_units
#print axioms A108866Core.weighted_reflection
#print axioms A108866Core.sum_inverse_sq_residues
#print axioms A108866Core.sum_inverse_sq_blocks
#print axioms A108866Core.coe_reciprocal
#print axioms A108866Core.pow_dvd_reciprocal_sq_blocks
#print axioms A108866Core.pow_dvd_reciprocal_pair_blocks
#print axioms A108866Core.pow_dvd_product_reflect
#print axioms A108866Core.binomial_factorization
#print axioms A108866Core.valuation_recurrence
#print axioms A108866Core.cofactor_obstruction
#print axioms A108866Core.prime_power_obstruction
#print axioms A108866Core.local_test_iff_previous
