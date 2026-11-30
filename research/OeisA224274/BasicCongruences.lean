import OMAStatements.S_oeis_a224274
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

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

private theorem rising_prod (n : ℕ) (hn : 0 < n) :
    (∏ j ∈ range (n-1), (j+1)) * a n = ∏ j ∈ range (n-1), (3*n+(j+1)) := by
  rw [prod_range_add_one_eq_factorial, a_eq_choose hn, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, ← prod_range_reflect (fun j => 4*n-1-j)]
  exact prod_congr rfl fun j hj => by have := mem_range.mp hj; omega

private theorem prod_scaled_indices (p m : ℕ) (hp : 0 < p) (hm : 0 < m) (f : ℕ → ℕ) :
    (∏ j ∈ (range (p*m-1)).filter (fun j => p ∣ j+1), f (j+1)) =
      ∏ j ∈ range (m-1), f (p*(j+1)) := by
  symm
  refine prod_bij (fun j _ => p*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    have h := mem_range.mp hj
    have hlt : p*(j+1) < p*m := Nat.mul_lt_mul_of_pos_left (show j + 1 < m by omega) hp
    have hpos : 1 ≤ p*(j+1) := Nat.mul_pos hp (Nat.succ_pos j)
    have hlt' : p*(j+1)-1 < p*m-1 := Nat.sub_lt_sub_right hpos hlt
    refine mem_filter.mpr ⟨mem_range.mpr hlt', ?_⟩
    rw [Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos j))]
    exact dvd_mul_right _ _
  · intro i _ j _ h
    have he := congrArg (fun t : ℕ => t+1) h
    simp only [Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos i)),
      Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos j))] at he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp he)
  · intro j hj
    obtain ⟨hj, h⟩ := mem_filter.mp hj
    obtain ⟨k, hk⟩ := h
    have hkpos : 0 < k := by by_contra h; simp [show k = 0 by omega] at hk
    have hklt : k < m := by
      have hj' := mem_range.mp hj
      by_contra h
      have hmul := Nat.mul_le_mul_left p (show m ≤ k by omega)
      omega
    refine ⟨k-1, mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hkpos, ← hk]
    omega
  · intro j _
    rw [Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos j))]

private theorem prod_scale_split (p m c : ℕ) (hp : 0 < p) (hm : 0 < m) :
    (∏ j ∈ range (p*m-1), (p*c+(j+1))) =
      p^(m-1) * (∏ j ∈ range (m-1), (c+(j+1))) *
        (∏ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), (p*c+(j+1))) := by
  conv_lhs => rw [← prod_filter_mul_prod_filter_not (p := fun j => p ∣ j+1)]
  rw [prod_scaled_indices p m hp hm (fun j => p*c+j)]
  simp_rw [← Nat.mul_add]
  rw [prod_mul_distrib, prod_const, card_range]

private theorem prime_scaled_identity (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    (∏ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), (j+1)) * a (p*m) =
    a m * (∏ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), (3*(p*m)+(j+1))) := by
  let B := ∏ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), (j+1)
  let C := ∏ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), (3*(p*m)+(j+1))
  let A := ∏ j ∈ range (m-1), (j+1)
  have den : (∏ j ∈ range (p*m-1), (j+1)) = p^(m-1)*A*B := by
    simpa only [A, B, Nat.mul_zero, Nat.zero_add] using prod_scale_split p m 0 hp hm
  have num : (∏ j ∈ range (p*m-1), (3*(p*m)+(j+1))) = p^(m-1)*(A*a m)*C := by
    have h := prod_scale_split p m (3*m) hp hm
    rw [show p*(3*m)=3*(p*m) by ring, ← rising_prod m hm] at h
    exact h
  have h := rising_prod (p*m) (Nat.mul_pos hp hm)
  rw [den, num] at h
  have hpos : 0 < p^(m-1)*A := Nat.mul_pos (Nat.pow_pos hp) (prod_pos fun _ _ => by positivity)
  apply Nat.eq_of_mul_eq_mul_left hpos
  simpa only [Nat.mul_assoc] using h

/-- A single prime scale can be removed modulo any power of that prime dividing the
shift in the numerators of the extra factors. -/
theorem a_prime_scale_modEq {p m k : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hdiv : p^k ∣ 3*(p*m)) : a (p*m) ≡ a m [MOD p^k] := by
  let S := (range (p*m-1)).filter (fun j => ¬p ∣ j+1)
  let B := ∏ j ∈ S, (j+1)
  let C := ∏ j ∈ S, (3*(p*m)+(j+1))
  have hu : IsUnit (B : ZMod (p^k)) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.coprime_prod_left_iff.mpr
    intro j hj
    exact hp.coprime_pow_of_not_dvd (mem_filter.mp hj).2
  have hc : (C : ZMod (p^k)) = (B : ZMod (p^k)) := by
    dsimp only [B,C]
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro j _
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_add]
  have h := congrArg (fun x : ℕ => (x : ZMod (p^k))) (prime_scaled_identity p m hp.pos hm)
  change ((B*a (p*m) : ℕ) : ZMod (p^k)) = ↑(a m*C) at h
  rw [Nat.cast_mul, Nat.cast_mul, hc, mul_comm (a m : ZMod (p^k))] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hu.mul_left_cancel h)

/-- Scaling by an arbitrary power of three preserves the term modulo nine. -/
theorem a_three_pow_mul_modEq_nine (e m : ℕ) (hm : 0 < m) :
    a (3^e*m) ≡ a m [MOD 9] := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using Nat.ModEq.refl (a m)
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc]
    have h : 3^2 ∣ 3*(3*(3^e*m)) := ⟨3^e*m, by ring⟩
    exact (a_prime_scale_modEq Nat.prime_three (by positivity) h).trans ih

/-- Twice a positive power of any prime lies outside the A224274 congruence. -/
theorem not_congruent_twice_prime_pow (p e : ℕ) [Fact p.Prime] (he : 0 < e) :
    ¬ a (p^e*2) ≡ 1 [MOD (p^e*2)^3] := by
  by_cases h₂ : p = 2
  · subst p
    rw [← pow_succ]
    exact not_congruent_two_pow (e+1) (Nat.succ_pos _)
  · intro h
    have hdiv := cofactor_prime_dvd he (by decide : 2 ≤ 2) h
    rw [show a 2 - 1 = 3 * 2 by decide] at hdiv
    have hp : p.Prime := Fact.out
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((hp.dvd_mul.mp hdiv).resolve_right (fun hd => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))
    subst p
    have hdiv' : 3 ∣ 3^e*2 := (dvd_pow_self _ he.ne').trans (dvd_mul_right _ _)
    have hN : 9 ∣ (3^e*2)^3 := (by decide : 9 ∣ 3^3).trans (pow_dvd_pow_of_dvd hdiv' 3)
    have hc := (a_three_pow_mul_modEq_nine e 2 (by decide)).symm.trans (h.of_dvd hN)
    exact (by decide : ¬ a 2 ≡ 1 [MOD 9]) hc

section PairedScaling

open scoped Classical

/-- Complementary unit factors cancel the linear term and preserve the binomial coefficient
at any power of the prime dividing (12n^2), provided there is no unit midpoint. -/
theorem a_prime_scale_modEq_paired {p m k : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmid : ∀ x : ℕ, 2*x = p*m → p ∣ x) (hdiv : p^k ∣ 12*(p*m)^2) :
    a (p*m) ≡ a m [MOD p^k] := by
  let N := p*m
  let S := (range (N-1)).filter (fun j => ¬p ∣ j+1)
  let g (j : ℕ) := N-2-j
  let x (j : ℕ) : ZMod (p^k) := ((j+1 : ℕ) : ZMod (p^k))
  let y (j : ℕ) : ZMod (p^k) := ((3*N+(j+1) : ℕ) : ZMod (p^k))
  let u (j : ℕ) : (ZMod (p^k))ˣ :=
    if h : ¬p ∣ j+1 then ZMod.unitOfCoprime (j+1) (hp.coprime_pow_of_not_dvd h) else 1
  let f (j : ℕ) : ZMod (p^k) := y j * ↑((u j)⁻¹)
  have sum_indices (j : ℕ) (hj : j ∈ S) : (g j+1)+(j+1)=N := by
    have h := mem_range.mp (mem_filter.mp hj).1
    dsimp only [g]
    omega
  have gmem (j : ℕ) (hj : j ∈ S) : g j ∈ S := by
    have hN : p ∣ N := dvd_mul_right _ _
    have hs := sum_indices j hj
    have hn : ¬p ∣ j+1 := (mem_filter.mp hj).2
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), fun h => hn ((Nat.dvd_add_iff_right h).mpr (hs ▸ hN))⟩
  have uval (j : ℕ) (hj : j ∈ S) : (u j : ZMod (p^k)) = x j := by
    dsimp only [u,x]
    rw [dif_pos (mem_filter.mp hj).2, ZMod.coe_unitOfCoprime]
  have funit (j : ℕ) (hj : j ∈ S) : IsUnit (x j) := ⟨u j, uval j hj⟩
  have cancel (j : ℕ) (hj : j ∈ S) : f j*x j = y j := by
    rw [← uval j hj]
    dsimp only [f]
    rw [mul_assoc, ← Units.val_mul]
    simp
  have hsum (j : ℕ) (hj : j ∈ S) : x (g j)+x j = (N : ZMod (p^k)) := by
    dsimp only [x]
    rw [← Nat.cast_add, sum_indices j hj]
  have h12 : (12 : ZMod (p^k))*(N : ZMod (p^k))^2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (12*N^2) _).mpr hdiv
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hpair (j : ℕ) (hj : j ∈ S) : y j*y (g j)=x j*x (g j) := by
    dsimp only [y,x]
    push_cast
    have he := hsum j hj
    dsimp only [x] at he
    push_cast at he
    linear_combination (3*(N : ZMod (p^k)))*he + h12
  have hpairs : ∏ j ∈ S, f j = 1 := by
    refine prod_involution (fun j _ => g j) ?_ ?_ gmem ?_
    · intro j hj
      apply ((funit j hj).mul (funit (g j) (gmem j hj))).mul_right_cancel
      calc
        _ = (f j*x j)*(f (g j)*x (g j)) := by ring
        _ = y j*y (g j) := by rw [cancel j hj, cancel _ (gmem j hj)]
        _ = _ := by rw [hpair j hj, one_mul]
    · intro j hj _ he
      have s := sum_indices j hj
      rw [he] at s
      exact (mem_filter.mp hj).2 (hmid _ (by dsimp only [N] at s; omega))
    · intro j hj
      have h := mem_range.mp (mem_filter.mp hj).1
      dsimp only [g]
      omega
  have hprod : (∏ j ∈ S, y j) = ∏ j ∈ S, x j := by
    calc
      _ = ∏ j ∈ S, f j * x j := prod_congr rfl fun j hj => (cancel j hj).symm
      _ = _ := by rw [prod_mul_distrib, hpairs, one_mul]
  have hU : IsUnit (∏ j ∈ S, x j) := by
    have ht : (∏ j ∈ S, (j+1)).Coprime (p^k) :=
      Nat.coprime_prod_left_iff.mpr fun j hj => hp.coprime_pow_of_not_dvd (mem_filter.mp hj).2
    simpa only [Nat.cast_prod, x] using (ZMod.isUnit_iff_coprime _ _).mpr ht
  have he := congrArg (fun z : ℕ => (z : ZMod (p^k))) (prime_scaled_identity p m hp.pos hm)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  change (∏ j ∈ S, x j)*(a N : ZMod (p^k)) =
    (a m : ZMod (p^k))*(∏ j ∈ S, y j) at he
  rw [hprod, mul_comm (a m : ZMod (p^k))] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hU.mul_left_cancel he)

/-- A later prime power reduces to any chosen earlier positive power at a fixed modulus. -/
theorem a_odd_prime_pow_modEq_initial (p r e m : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    a (p^(r+e)*m) ≡ a (p^r*m) [MOD p^(2*(r+1))] := by
  have hpnd : ¬p ∣ 2 := (Nat.dvd_prime Nat.prime_two).not.mpr (not_or.mpr ⟨hp.ne_one, hp2⟩)
  induction e with
  | zero => simpa only [Nat.add_zero] using Nat.ModEq.refl (a (p^r*m))
  | succ e ih =>
    rw [show p^(r+(e+1))*m = p*(p^(r+e)*m) by rw [Nat.add_succ, pow_succ', Nat.mul_assoc]]
    let b := p^(r+e)*m
    have hmid (x : ℕ) (h : 2*x=p*b) : p ∣ x :=
      (hp.dvd_mul.mp (h ▸ dvd_mul_right p b)).resolve_left hpnd
    have hpow : p^(r+1) ∣ p*b := by
      change p^(r+1) ∣ p*(p^(r+e)*m)
      rw [← Nat.mul_assoc, ← pow_succ']
      exact (Nat.pow_dvd_pow p (show r+1 ≤ r+e+1 by omega)).trans (dvd_mul_right _ _)
    have hhigh : p^(2*(r+1)) ∣ (p*b)^2 := by
      rw [Nat.mul_comm 2, pow_mul]
      exact pow_dvd_pow_of_dvd hpow _
    exact (a_prime_scale_modEq_paired hp (Nat.mul_pos (Nat.pow_pos hp.pos) hm) hmid
      (hhigh.trans (dvd_mul_left _ _))).trans ih

/-- Higher powers of an odd prime can be removed down to one power modulo p^4. -/
theorem a_odd_prime_pow_modEq_four (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    a (p^(e+1)*m) ≡ a (p*m) [MOD p^4] := by
  have h := a_odd_prime_pow_modEq_initial p 1 e m hp hp2 hm
  rwa [Nat.add_comm 1 e, pow_one] at h

/-- A counterexample at a composite prime power forces a counterexample at the prime square. -/
theorem prime_pow_candidate_forces_square (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e)
    (h : a (p^e) ≡ 1 [MOD (p^e)^3]) :
    a (p^2) ≡ 1 [MOD (p^2)^3] := by
  by_cases hp2 : p=2
  · subst p
    exact (not_congruent_two_pow e (by omega) h).elim
  · have hco := a_odd_prime_pow_modEq_initial p 2 (e-2) 1 hp hp2 (by decide)
    rw [Nat.add_sub_of_le he, Nat.mul_one, Nat.mul_one] at hco
    have hd : p^(2*3) ∣ (p^e)^3 := by
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (show 2*3 ≤ e*3 by omega)
    have := hco.symm.trans (h.of_dvd hd)
    rwa [← pow_mul]

/-- The existence of a counterexample among composite prime powers is equivalent to
the existence of one among prime squares. -/
theorem exists_prime_pow_candidate_iff_square :
    (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ a (p^e) ≡ 1 [MOD (p^e)^3]) ↔
      (∃ p : ℕ, p.Prime ∧ a (p^2) ≡ 1 [MOD (p^2)^3]) := by
  constructor
  · rintro ⟨p,e,hp,he,h⟩
    exact ⟨p,hp,prime_pow_candidate_forces_square p e hp he h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,2,hp,le_rfl,h⟩

/-- Removing all but one factor of two preserves the term modulo 64. -/
theorem a_double_pow_modEq_64 (e m : ℕ) (hm : 0 < m) :
    a (2^(e+1)*m) ≡ a (2*m) [MOD 64] := by
  induction e with
  | zero => simpa only [Nat.zero_add,pow_one] using Nat.ModEq.refl (a (2*m))
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc]
    let b := 2^(e+1)*m
    have hb : 2 ∣ b := (dvd_pow_self _ (Nat.succ_ne_zero e)).trans (dvd_mul_right _ _)
    have hmid (x : ℕ) (h : 2*x=2*b) : 2 ∣ x := (Nat.eq_of_mul_eq_mul_left (by decide) h) ▸ hb
    have hfour : 4 ∣ 2*b := Nat.mul_dvd_mul_left 2 hb
    have hprod : (4 : ℕ)*4^2 ∣ 12*(2*b)^2 :=
      mul_dvd_mul (by decide : 4 ∣ 12) (pow_dvd_pow_of_dvd hfour 2)
    have h64 : (2 : ℕ)^6 ∣ 12*(2*b)^2 := hprod
    exact (a_prime_scale_modEq_paired Nat.prime_two (by positivity) hmid h64).trans ih

/-- An obstruction modulo the fourth power of an odd prime excludes all its composite powers. -/
theorem not_congruent_odd_prime_pow_of_seed (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hseed : ¬ a p ≡ 1 [MOD p^4]) :
    ¬ a (p^(e+1)) ≡ 1 [MOD (p^(e+1))^3] := by
  intro h
  have hmod : p^4 ∣ (p^(e+1))^3 := by
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (show 4 ≤ (e+1)*3 by omega)
  have hco := a_odd_prime_pow_modEq_four p e 1 hp hp2 (by decide)
  simp only [Nat.mul_one] at hco
  exact hseed (hco.symm.trans (h.of_dvd hmod))

/-- No strictly composite power of three satisfies the A224274 congruence. -/
theorem not_congruent_three_pow (t : ℕ) (ht : 2 ≤ t) :
    ¬ a (3^t) ≡ 1 [MOD (3^t)^3] := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by omega)
  exact not_congruent_odd_prime_pow_of_seed 3 e Nat.prime_three (by decide) (by omega) (by decide)

/-- A congruence obstruction at an even index propagates along successive doublings
when the modulus is 64 and there have been at least two doublings of the cofactor. -/
theorem not_congruent_double_pow_of_mod64 (e m : ℕ) (he : 1 ≤ e) (hm : 0 < m)
    (hseed : ¬ a (2*m) ≡ 1 [MOD 64]) :
    ¬ a (2^(e+1)*m) ≡ 1 [MOD (2^(e+1)*m)^3] := by
  intro h
  have hfour : 4 ∣ 2^(e+1)*m := (Nat.pow_dvd_pow 2 (show 2 ≤ e+1 by omega)).trans
    (dvd_mul_right _ _)
  have h64 : 64 ∣ (2^(e+1)*m)^3 := pow_dvd_pow_of_dvd hfour 3
  exact hseed ((a_double_pow_modEq_64 e m hm).symm.trans (h.of_dvd h64))

end PairedScaling

section CubicScaling

open scoped Classical

private theorem prod_one_add_sqzero {R : Type*} [CommRing R] {ι : Type*}
    (c : R) (hc : c*c = 0) (S : Finset ι) (f : ι → R) :
    (∏ j ∈ S, (1+c*f j)) = 1+c*(∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih]
    linear_combination f j*(∑ k ∈ s, f k)*hc

private theorem inv_square_sum_field (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, (x⁻¹)^2) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let inv : ZMod p ≃ ZMod p := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  have hInv : (∑ x : ZMod p, (x⁻¹)^2) = ∑ x : ZMod p, x^2 :=
    Fintype.sum_equiv inv _ _ (fun _ => rfl)
  rw [hInv]
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨(↑), Units.val_injective⟩
  have h : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! (isUnit_iff_ne_zero (a := x))
  rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton,
    zero_pow (by decide : 2 ≠ 0), add_zero, ← h, sum_map]
  have hd : ¬ (p-1) ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa [φ, ZMod.card, hd] using FiniteField.sum_pow_units (ZMod p) 2

private theorem inv_square_sum_range (p m : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ j ∈ range (p*m), ((((j+1 : ℕ) : ZMod p)⁻¹)^2)) = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have one_period : (∑ j ∈ range p, ((((j+1 : ℕ) : ZMod p)⁻¹)^2)) = 0 := by
    have key (i : Fin p) : ZMod.finEquiv p i = (i.val : ZMod p) := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
      apply ZMod.val_injective
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      rfl
    rw [← Fin.sum_univ_eq_sum_range, ← inv_square_sum_field p hp5]
    exact Fintype.sum_equiv ((ZMod.finEquiv p).toEquiv.trans (Equiv.addRight 1)) _ _ (by
      intro i
      change ((((i.val+1 : ℕ) : ZMod p)⁻¹)^2) = (((ZMod.finEquiv p i+1)⁻¹)^2)
      rw [key, Nat.cast_succ])
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add, ← one_period]
    apply sum_congr rfl
    intro j _
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private theorem inv_square_sum_units_range (p m : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hm : 0 < m) :
    (∑ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), ((((j+1 : ℕ) : ZMod p)⁻¹)^2)) = 0 := by
  let f (j : ℕ) : ZMod p := ((((j+1 : ℕ) : ZMod p)⁻¹)^2)
  change (∑ j ∈ (range (p*m-1)).filter (fun j => ¬p ∣ j+1), f j) = 0
  have hpos : 0 < p*m := Nat.mul_pos (Fact.out : p.Prime).pos hm
  have zero_of_dvd (j : ℕ) (hj : p ∣ j+1) : f j = 0 := by
    dsimp only [f]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hj, inv_zero, zero_pow (by decide : 2 ≠ 0)]
  calc
    _ = ∑ j ∈ range (p*m-1), f j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : p ∣ j+1
      · simp [h, zero_of_dvd j h]
      · simp [h]
    _ = ∑ j ∈ range (p*m), f j := by
      conv_rhs => rw [← Nat.sub_add_cancel hpos, sum_range_succ]
      rw [zero_of_dvd _ (by rw [Nat.sub_add_cancel hpos]; exact dvd_mul_right _ _), add_zero]
    _ = _ := inv_square_sum_range p m hp5

/-- For primes at least five this scaling preserves the binomial coefficient
modulo the cube of the prime. -/
theorem a_prime_scale_modEq_cube {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) :
    a (p*m) ≡ a m [MOD p^3] := by
  let : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let N := p*m
  let S := (range (N-1)).filter (fun j => ¬p ∣ j+1)
  let g (j : ℕ) := N-2-j
  let x (j : ℕ) : ZMod (p^3) := ((j+1 : ℕ) : ZMod (p^3))
  let y (j : ℕ) : ZMod (p^3) := ((3*N+(j+1) : ℕ) : ZMod (p^3))
  let B := ∏ j ∈ S, (j+1)
  let C := ∏ j ∈ S, (3*N+(j+1))
  let c : ZMod (p^3) := ((12*N^2 : ℕ) : ZMod (p^3))
  have hN : p ∣ N := dvd_mul_right _ _
  have sum_indices (j : ℕ) (hj : j ∈ S) : (g j+1)+(j+1)=N := by
    have h := mem_range.mp (mem_filter.mp hj).1
    dsimp only [g]
    omega
  have gmem (j : ℕ) (hj : j ∈ S) : g j ∈ S := by
    have hs := sum_indices j hj
    have hn : ¬p ∣ j+1 := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      fun h => hn ((Nat.dvd_add_iff_right h).mpr (hs ▸ hN))⟩
  have gg (j : ℕ) (hj : j ∈ S) : g (g j) = j := by
    have h := mem_range.mp (mem_filter.mp hj).1
    dsimp only [g]
    omega
  have prod_invariant (f : ℕ → ZMod (p^3)) : (∏ j ∈ S, f (g j)) = ∏ j ∈ S, f j := by
    refine prod_bij (fun j _ => g j) gmem ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj eq
      exact (gg i hi).symm.trans ((congrArg g eq).trans (gg j hj))
    · intro j hj
      exact ⟨g j, gmem j hj, gg j hj⟩
  have co (j : ℕ) (hj : j ∈ S) : (j+1).Coprime (p^3) :=
    hp.coprime_pow_of_not_dvd (mem_filter.mp hj).2
  let u (j : ℕ) : (ZMod (p^3))ˣ :=
    if h : j ∈ S then ZMod.unitOfCoprime ((j+1)*(g j+1)) ((co j h).mul_left (co (g j) (gmem j h)))
    else 1
  let b (j : ℕ) : ZMod (p^3) := ↑((u j)⁻¹)
  have uval (j : ℕ) (hj : j ∈ S) : (u j : ZMod (p^3)) = x j*x (g j) := by
    dsimp only [u,x]
    rw [dif_pos hj, ZMod.coe_unitOfCoprime, Nat.cast_mul]
  have bval (j : ℕ) (hj : j ∈ S) : b j*(x j*x (g j)) = 1 := by
    rw [← uval j hj]
    dsimp only [b]
    rw [← Units.val_mul]
    simp
  have pair_eq (j : ℕ) (hj : j ∈ S) : y j*y (g j) = (x j*x (g j))*(1+c*b j) := by
    have hsum : x (g j)+x j = (N : ZMod (p^3)) := by
      dsimp only [x]
      rw [← Nat.cast_add, sum_indices j hj]
    have hdiff : y j*y (g j) = x j*x (g j)+c := by
      dsimp only [y,x,c] at *
      push_cast at *
      linear_combination (3*(N : ZMod (p^3)))*hsum
    rw [hdiff, mul_add, mul_one]
    rw [show x j*x (g j)*(c*b j) = c*(b j*(x j*x (g j))) by ring, bval j hj, mul_one]
  have hcDiv : p^2 ∣ 12*N^2 := (pow_dvd_pow_of_dvd hN 2).trans (dvd_mul_left _ _)
  have hc : c*c = 0 := by
    have hd : p^3 ∣ (12*N^2)*(12*N^2) := (Nat.pow_dvd_pow p (by decide : 3 ≤ 2+2)).trans
      (by rw [pow_add]; exact mul_dvd_mul hcDiv hcDiv)
    dsimp only [c]
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let R := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  have b_reduction (j : ℕ) (hj : j ∈ S) :
      R (b j) = -((((j+1 : ℕ) : ZMod p)⁻¹)^2) := by
    let t : ZMod p := ((j+1 : ℕ) : ZMod p)
    have ht : t ≠ 0 := fun h => (mem_filter.mp hj).2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hg : ((g j+1 : ℕ) : ZMod p) = -t := by
      apply eq_neg_of_add_eq_zero_left
      dsimp only [t]
      rw [← Nat.cast_add, sum_indices j hj, (ZMod.natCast_eq_zero_iff _ _).mpr hN]
    have hb := congrArg R (bval j hj)
    dsimp only [x] at hb
    rw [map_mul, map_mul, map_natCast, map_natCast, map_one, hg] at hb
    change R (b j)*(t*(-t)) = 1 at hb
    calc
      _ = 1/(t*(-t)) := (eq_div_iff (mul_ne_zero ht (neg_ne_zero.mpr ht))).mpr hb
      _ = _ := by
        change 1/(t*(-t)) = -(t⁻¹)^2
        field_simp [ht]
  let v := ∑ j ∈ S, b j
  have hR : R v = 0 := by
    dsimp only [v]
    rw [map_sum]
    calc
      _ = ∑ j ∈ S, -((((j+1 : ℕ) : ZMod p)⁻¹)^2) := sum_congr rfl b_reduction
      _ = _ := by
        rw [sum_neg_distrib]
        exact neg_eq_zero.mpr (inv_square_sum_units_range p m hp5 hm)
  have cv : c*v = 0 := by
    have hv : (v.val : ZMod (p^3)) = v := ZMod.natCast_zmod_val v
    have hpd : p ∣ v.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [← map_natCast R, hv, hR])
    have hd : p^3 ∣ (12*N^2)*v.val :=
      (dvd_of_eq (pow_succ p 2)).trans (mul_dvd_mul hcDiv hpd)
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa only [Nat.cast_mul, hv, c] using hh
  have C2 : (C : ZMod (p^3))^2 = (B : ZMod (p^3))^2 := by
    dsimp only [C,B]
    simp only [Nat.cast_prod]
    change (∏ j ∈ S, y j)^2 = (∏ j ∈ S, x j)^2
    calc
      _ = ∏ j ∈ S, y j*y (g j) := by rw [prod_mul_distrib, prod_invariant y, pow_two]
      _ = ∏ j ∈ S, (x j*x (g j))*(1+c*b j) := prod_congr rfl pair_eq
      _ = (∏ j ∈ S, x j)^2 := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_invariant x, prod_one_add_sqzero c hc,
          show (∑ j ∈ S, b j) = v by rfl, cv, add_zero, mul_one, pow_two]
  have Cmod : (C : ZMod p) = (B : ZMod p) := by
    dsimp only [C,B]
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro j _
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_of_dvd_right hN 3), zero_add]
  have Bnd : ¬p ∣ B := by
    intro h
    obtain ⟨j,hj,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (mem_filter.mp hj).2 hd
  have hsum_unit : IsUnit ((C : ZMod (p^3))+(B : ZMod (p^3))) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply hp.coprime_pow_of_not_dvd
    intro hd
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Cmod, ← two_mul] at h
    have two_ne : (2 : ZMod p) ≠ 0 := by
      intro he
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he))
    exact Bnd ((ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp h).resolve_left two_ne))
  have CB : (C : ZMod (p^3))=(B : ZMod (p^3)) := hsum_unit.mul_left_cancel (by linear_combination C2)
  have hB : IsUnit (B : ZMod (p^3)) := (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_pow_of_not_dvd Bnd)
  have h := congrArg (fun z : ℕ => (z : ZMod (p^3))) (prime_scaled_identity p m hp.pos hm)
  change ((B*a N : ℕ) : ZMod (p^3))=↑(a m*C) at h
  rw [Nat.cast_mul, Nat.cast_mul, CB, mul_comm (a m : ZMod (p^3))] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hB.mul_left_cancel h)

/-- Multiplying an index by any odd prime preserves the term modulo the cube of the prime. -/
theorem a_odd_prime_scale_modEq_cube (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    a (p*m) ≡ a m [MOD p^3] := by
  by_cases h3 : p = 3
  · subst p
    have hmid (x : ℕ) (hx : 2*x=3*m) : 3 ∣ x :=
      (Nat.prime_three.dvd_mul.mp (hx ▸ dvd_mul_right 3 m)).resolve_left (by decide)
    have hdiv : 3^3 ∣ 12*(3*m)^2 := ⟨4*m^2, by ring⟩
    exact a_prime_scale_modEq_paired Nat.prime_three hm hmid hdiv
  · have hp5 : 5 ≤ p := by
      have ho := hp.eq_two_or_odd.resolve_left hp2
      have ht := hp.two_le
      omega
    exact a_prime_scale_modEq_cube hp hp5 hm

/-- All factors of an odd prime can be removed from the index modulo its cube. -/
theorem a_odd_prime_pow_mul_modEq_cube (p e m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    a (p^e*m) ≡ a m [MOD p^3] := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using Nat.ModEq.refl (a m)
  | succ e ih =>
    rw [show p^(e+1)*m = p*(p^e*m) by rw [pow_succ', Nat.mul_assoc]]
    exact (a_odd_prime_scale_modEq_cube p (p^e*m) hp hp2 (Nat.mul_pos (Nat.pow_pos hp.pos) hm)).trans ih

/-- A solution whose index has an odd prime factor forces the cube of that prime to
divide its cofactor term minus one. -/
theorem cofactor_prime_cube_dvd {p e m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e) (hm : 2 ≤ m)
    (h : a (p^e*m) ≡ 1 [MOD (p^e*m)^3]) : p^3 ∣ a m-1 := by
  have hpN : p ∣ p^e*m := (dvd_pow_self _ he.ne').trans (dvd_mul_right _ _)
  have hcube := h.of_dvd (pow_dvd_pow_of_dvd hpN 3)
  have hlo : 1 ≤ a m := (show 1 ≤ m by omega).trans (index_le_a (by omega))
  apply (Nat.modEq_iff_dvd' hlo).mp
  exact ((a_odd_prime_pow_mul_modEq_cube p e m hp hp2 (by omega)).symm.trans hcube).symm

end CubicScaling

section SmallCofactors

private def fastA (n : ℕ) : ℕ := (4*n-1).descFactorial (n-1) / (n-1).factorial

private theorem fastA_eq {n : ℕ} (hn : 0 < n) : fastA n = a n := by
  rw [a_eq_choose hn, Nat.choose_eq_descFactorial_div_factorial]
  rfl

private theorem small_range_bound :
    ∀ m : Fin 13, fastA m.val - 1 < (3000 : ℕ)^3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem small_odd_cube_check :
    ∀ m : Fin 13, 2 ≤ m.val → ∀ p : Fin 3000, p.val % 2 = 1 →
      ¬p.val ∣ m.val → ¬p.val^3 ∣ fastA m.val-1 := by decide +kernel

private theorem small_even_check :
    ∀ m : Fin 13, 2 ≤ m.val →
      (¬ fastA (2*m.val) ≡ 1 [MOD 64]) ∧
      (¬ fastA (2*m.val) ≡ 1 [MOD (2*m.val)^3]) := by decide +kernel

/-- Prime-free cofactors between two and twelve exclude all exponents of the removed prime. -/
theorem not_congruent_small_prime_free_cofactor {p e m : ℕ}
    (hp : p.Prime) (he : 0 < e) (hm : 2 ≤ m) (hmax : m ≤ 12) (hfree : ¬p ∣ m) :
    ¬ a (p^e*m) ≡ 1 [MOD (p^e*m)^3] := by
  let k : Fin 13 := ⟨m, by omega⟩
  have hpositive : 0 < a m-1 := by
    have h := index_le_a (show 0 < m by omega)
    omega
  by_cases hp2 : p = 2
  · subst p
    have hc := small_even_check k hm
    change (¬ fastA (2*m) ≡ 1 [MOD 64]) ∧ (¬ fastA (2*m) ≡ 1 [MOD (2*m)^3]) at hc
    rw [fastA_eq (show 0 < 2*m by omega)] at hc
    by_cases h₁ : e=1
    · subst e
      simpa only [pow_one] using hc.2
    · have h := not_congruent_double_pow_of_mod64 (e-1) m (by omega) (by omega) hc.1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ e)] at h
  · intro h
    have hd := cofactor_prime_cube_dvd hp hp2 he hm h
    have hlt : p < 3000 := by
      by_contra hh
      have hcube : (3000 : ℕ)^3 ≤ p^3 := Nat.pow_le_pow_left (by omega) _
      have hsize := Nat.le_of_dvd hpositive hd
      have bound := small_range_bound k
      change fastA m-1 < _ at bound
      rw [fastA_eq (show 0 < m by omega)] at bound
      exact (not_lt_of_ge (hcube.trans hsize)) bound
    have hs := small_odd_cube_check k hm ⟨p, hlt⟩ (hp.eq_two_or_odd.resolve_left hp2) hfree
    exact hs (by simpa only [k, fastA_eq (show 0 < m by omega)] using hd)

end SmallCofactors

#print axioms a_prime_power_mul_modEq
#print axioms cofactor_prime_dvd
#print axioms not_congruent_of_large_prime_factor

end A224274Converse

#print axioms A224274Converse.not_congruent_two_pow

#print axioms A224274Converse.a_prime_scale_modEq
#print axioms A224274Converse.not_congruent_twice_prime_pow

#print axioms A224274Converse.a_prime_scale_modEq_paired
#print axioms A224274Converse.not_congruent_odd_prime_pow_of_seed
#print axioms A224274Converse.not_congruent_three_pow
#print axioms A224274Converse.not_congruent_double_pow_of_mod64

#print axioms A224274Converse.a_odd_prime_pow_modEq_initial
#print axioms A224274Converse.exists_prime_pow_candidate_iff_square

#print axioms A224274Converse.a_prime_scale_modEq_cube
#print axioms A224274Converse.cofactor_prime_cube_dvd

#print axioms A224274Converse.not_congruent_small_prime_free_cofactor
