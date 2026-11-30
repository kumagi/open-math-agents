import OMAStatements.S_oeis_a224274
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.BigOperators

open Finset
open OMA.S_oeis_a224274

namespace A224274Converse

/-- The division by four can be eliminated at every positive index. -/
theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    a n = (4*n-1).choose (n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hs : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hs] at h
  have hc : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [a, htop, ← hc]

private theorem choose_scale_sub_one (p x y : ℕ) [Fact p.Prime] (hx : 0 < x) (hy : 0 < y) :
    (p*x-1).choose (p*y-1) ≡ (x-1).choose (y-1) [MOD p] := by
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  have hdecomp (t : ℕ) (ht : 0 < t) : p*t-1 = p-1+(t-1)*p := by
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm t p]
    have hz : p ≤ p*t := by simpa using Nat.mul_le_mul_left p ht
    omega
  have hr (t : ℕ) (ht : 0 < t) : (p*t-1) % p = p-1 := by
    rw [hdecomp t ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hq (t : ℕ) (ht : 0 < t) : (p*t-1) / p = t-1 := by
    rw [hdecomp t ht, Nat.mul_comm (t-1) p, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := p*x-1) (k := p*y-1)
  rwa [hr x hx, hr y hy, hq x hx, hq y hy, Nat.choose_self, one_mul] at h

/-- Lucas's theorem removes every factor of the tested prime from the index. -/
theorem a_prime_power_mul_modEq (p e m : ℕ) [Fact p.Prime] (hm : 0 < m) :
    a (p^e*m) ≡ a m [MOD p] := by
  have hp : p.Prime := Fact.out
  induction e with
  | zero => simpa only [pow_zero, one_mul] using Nat.ModEq.refl (a m)
  | succ e ih =>
    have he : 0 < p^e*m := Nat.mul_pos (Nat.pow_pos hp.pos) hm
    have hx : 0 < 4*(p^e*m) := by positivity
    rw [pow_succ', Nat.mul_assoc, a_eq_choose (Nat.mul_pos hp.pos he)]
    have h := choose_scale_sub_one p (4*(p^e*m)) (p^e*m) hx he
    rw [show p*(4*(p^e*m)) = 4*(p*(p^e*m)) by ring, ← a_eq_choose he] at h
    exact h.trans ih

/-- The term dominates its index for positive indices. -/
theorem index_le_a {m : ℕ} (hm : 0 < m) : m ≤ a m := by
  rw [a_eq_choose hm]
  have hm' : m ≤ 4*m-1 := by omega
  have h := Nat.choose_le_choose (m-1) hm'
  rwa [Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right] at h

/-- A prime factor with a nontrivial cofactor must divide the cofactor term minus one. -/
theorem cofactor_prime_dvd {p e m : ℕ} [Fact p.Prime] (he : 0 < e) (hm : 2 ≤ m)
    (h : a (p^e*m) ≡ 1 [MOD (p^e*m)^3]) : p ∣ a m-1 := by
  have hdiv : p ∣ (p^e*m)^3 :=
    ((dvd_pow_self p he.ne').trans (dvd_mul_right _ _)).trans (dvd_pow_self _ (by decide))
  have hm' : 1 ≤ a m := (by omega : 1 ≤ m).trans (index_le_a (by omega))
  apply (Nat.modEq_iff_dvd' hm').mp
  exact ((a_prime_power_mul_modEq p e m (by omega)).symm.trans (h.of_dvd hdiv)).symm

/-- A prime factor larger than the cofactor term minus one excludes the index. -/
theorem not_congruent_of_large_prime_factor {p e m : ℕ} [Fact p.Prime]
    (he : 0 < e) (hm : 2 ≤ m) (hp : a m - 1 < p) :
    ¬ a (p^e*m) ≡ 1 [MOD (p^e*m)^3] := by
  have hm' : 2 ≤ a m := hm.trans (index_le_a (by omega))
  exact fun h => Nat.not_dvd_of_pos_of_lt (by omega) hp (cofactor_prime_dvd he hm h)

/-- At every positive power of two, the term is -1 modulo eight. -/
theorem a_two_pow_cast (t : ℕ) (ht : 0 < t) : (a (2^t) : ZMod 8) = -1 := by
  let N := 2^t
  let S := range (N-1)
  let v (j : ℕ) := (j+1).factorization 2
  let u (j : ℕ) := (j+1)/2^v j
  let w (j : ℕ) := 2^(t+2-v j)-u j
  let D := ∏ j ∈ S, 2^v j
  let U := ∏ j ∈ S, u j
  let W := ∏ j ∈ S, w j
  have hn : 0 < N := by positivity
  have hp := Nat.prime_two
  have hjN (j : ℕ) (hj : j ∈ S) : j+1 < N := by
    have h := mem_range.mp hj
    omega
  have hd (j : ℕ) : 2^v j ∣ j+1 :=
    (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mpr le_rfl
  have hsplit (j : ℕ) : 2^v j * u j = j+1 := by
    unfold u
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (hd j)
  have hvt (j : ℕ) (hj : j ∈ S) : v j < t := by
    by_contra h
    have h' := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mpr (show t ≤ v j by omega)
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (hjN j hj) h'
  have hU (j : ℕ) : ¬2 ∣ u j := by
    intro h
    have hh : 2^(v j+1) ∣ j+1 := by
      rw [pow_succ, ← hsplit j]
      exact Nat.mul_dvd_mul_left _ h
    exact (Nat.not_succ_le_self (v j)) ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mp hh)
  have hscale (j : ℕ) (hj : j ∈ S) : 2^v j * 2^(t+2-v j) = 4*N := by
    rw [← pow_add, show v j + (t+2-v j) = t+2 by have := hvt j hj; omega, pow_add]
    simp only [N]
    norm_num
    ring
  have hnum (j : ℕ) (hj : j ∈ S) : 4*N-1-j = 2^v j * w j := by
    dsimp only [w]
    rw [Nat.mul_sub_left_distrib, hscale j hj, hsplit j]
    omega
  have hfac : (N-1).factorial = D*U := by
    rw [Nat.factorial_eq_prod_range_add_one]
    dsimp only [D, U, S]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => (hsplit j).symm
  have hdesc : (4*N-1).descFactorial (N-1) = D*W := by
    rw [Nat.descFactorial_eq_prod_range]
    dsimp only [D, W, S]
    rw [← prod_mul_distrib]
    exact prod_congr rfl hnum
  have hratio : W = U*a N := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (4*N-1) (N-1)
    rw [hdesc, hfac, ← a_eq_choose hn, Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (prod_pos fun _ _ => by positivity) h
  have hneg (j : ℕ) (hj : j ∈ S) : (w j : ZMod 8) = -(u j : ZMod 8) := by
    have hle : u j ≤ 2^(t+2-v j) := by
      apply Nat.le_of_mul_le_mul_left (c := 2^v j) _ (by positivity)
      rw [hsplit j, hscale j hj]
      have := hjN j hj
      omega
    have h8 : 8 ∣ 2^(t+2-v j) := by
      change (2 : ℕ)^3 ∣ 2^(t+2-v j)
      exact Nat.pow_dvd_pow 2 (show 3 ≤ t+2-v j by have := hvt j hj; omega)
    dsimp only [w]
    rw [Nat.cast_sub hle, (ZMod.natCast_eq_zero_iff _ _).mpr h8, zero_sub]
  have hodd : Odd (N-1) := by
    obtain ⟨k, hk⟩ := dvd_pow_self 2 ht.ne'
    change N = 2*k at hk
    exact ⟨k-1, by omega⟩
  have hW : (W : ZMod 8) = -(U : ZMod 8) := by
    dsimp only [W, U]
    rw [Nat.cast_prod, Nat.cast_prod]
    calc
      _ = ∏ j ∈ S, -(u j : ZMod 8) := prod_congr rfl hneg
      _ = ∏ j ∈ S, (-1 : ZMod 8) * (u j : ZMod 8) :=
        prod_congr rfl fun j _ => (neg_one_mul (u j : ZMod 8)).symm
      _ = _ := by
        have hS : S.card = N-1 := card_range _
        rw [prod_mul_distrib, prod_const, hS, hodd.neg_one_pow, neg_one_mul]
  have hunit : IsUnit (U : ZMod 8) := by
    apply (ZMod.isUnit_iff_coprime U 8).mpr
    exact Nat.coprime_prod_left_iff.mpr fun j _ => hp.coprime_pow_of_not_dvd (m := 3) (hU j)
  have hcast : (W : ZMod 8) = (U : ZMod 8)*(a N : ZMod 8) := by
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : ZMod 8)) hratio
  apply hunit.mul_left_cancel
  rw [← hcast, hW, mul_neg_one]

/-- Powers of two do not satisfy the A224274 congruence. -/
theorem not_congruent_two_pow (t : ℕ) (ht : 0 < t) :
    ¬ a (2^t) ≡ 1 [MOD (2^t)^3] := by
  intro h
  have h8 : 8 ∣ (2^t)^3 := by
    rw [← pow_mul]
    exact Nat.pow_dvd_pow 2 (show 3 ≤ t*3 by omega)
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd h8)
  rw [a_two_pow_cast t ht, Nat.cast_one] at hc
  exact (by decide : (-1 : ZMod 8) ≠ 1) hc

#print axioms a_prime_power_mul_modEq
#print axioms cofactor_prime_dvd
#print axioms not_congruent_of_large_prime_factor

end A224274Converse

#print axioms A224274Converse.not_congruent_two_pow
