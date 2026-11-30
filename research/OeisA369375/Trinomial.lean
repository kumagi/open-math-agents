import OMAReductions.R_oeis_a369375_R1
import Mathlib.RingTheory.Polynomial.GaussLemma

set_option autoImplicit false

namespace A369375

open Polynomial

/-- All complex roots of the residual trinomial have norm greater than one. -/
theorem trinomial_root_norm_gt_one {a b : ℕ} (hab : b ∣ a) {z : ℂ}
    (hz : z^a-z^b+2 = 0) : 1 < ‖z‖ := by
  by_contra! hnorm
  have hbound (k : ℕ) : ‖z^k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hnorm
  have hre := congrArg Complex.re hz
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.zero_re] at hre
  have hreal : (z^b).re = 1 := by
    have ha := (abs_le.mp (Complex.abs_re_le_norm (z^a))).1
    have hb := Complex.re_le_norm (z^b)
    linarith [hbound a, hbound b]
  have himag : (z^b).im = 0 := by
    have hsq := Complex.sq_norm_sub_sq_re (z^b)
    rw [hreal, one_pow] at hsq
    have hl : ‖z^b‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hbound b)
    nlinarith [sq_nonneg (z^b).im]
  have hb : z^b = 1 := Complex.ext (by simpa using hreal) (by simpa using himag)
  obtain ⟨k, rfl⟩ := hab
  rw [pow_mul, hb, one_pow] at hz
  norm_num at hz

private theorem norm_int_eq_natAbs (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℝ)) (Int.natCast_natAbs z).symm

private theorem one_lt_norm_roots_product (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, 1 < ‖z‖) : 1 < ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons z s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hp : 1 ≤ ‖s.prod‖ := by
      by_cases hzero : s = 0
      · simp [hzero]
      · exact (ih hzero (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    exact hz.trans_le (le_mul_of_one_le_right (norm_nonneg _) hp)

private theorem one_lt_natAbs_const_of_roots {g : ℤ[X]} (hg : 0 < g.natDegree)
    (h : ∀ z ∈ (g.map (Int.castRingHom ℂ)).roots, 1 < ‖z‖) : 1 < (g.coeff 0).natAbs := by
  let G := g.map (Int.castRingHom ℂ)
  have hgnz : g ≠ 0 := by intro hh; simp [hh] at hg
  have hcard : G.roots.card = g.natDegree :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective g Int.cast_injective
  have hnonempty : G.roots ≠ 0 := by
    intro hzero
    rw [hzero, Multiset.card_zero] at hcard
    omega
  have hprod := one_lt_norm_roots_product _ hnonempty h
  have hlc : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective (Int.cast_injective) g, norm_int_eq_natAbs]
    exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hgnz))
  have ival : 1 < ‖G.coeff 0‖ := by
    rw [(IsAlgClosed.splits G).coeff_zero_eq_leadingCoeff_mul_prod_roots, norm_mul,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hprod.trans_le (le_mul_of_one_le_left (norm_nonneg _) hlc)
  have heq : G.coeff 0 = (g.coeff 0 : ℂ) := coeff_map _ _
  rw [heq, norm_int_eq_natAbs] at ival
  exact_mod_cast ival

/-- A monic integer polynomial with prime absolute constant term and every complex
root outside the closed unit disk is irreducible. -/
theorem irreducible_of_prime_const_of_roots {f : ℤ[X]} (hf : f.Monic)
    (hc : (f.coeff 0).natAbs.Prime)
    (hr : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).IsRoot z → 1 < ‖z‖) :
    Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c,hunit,rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [coeff_C_zero] at hc
    exact hc.ne_one (Int.isUnit_iff_natAbs_eq.mp hunit)
  · intro g h hfactor
    have hlead : g.leadingCoeff*h.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hfactor, hf.leadingCoeff]
    have hu : IsUnit (g.leadingCoeff*h.leadingCoeff) := by rw [hlead]; exact isUnit_one
    have unit_g := isUnit_of_mul_isUnit_left hu
    have unit_h := isUnit_of_mul_isUnit_right hu
    by_contra! hnone
    have hg : 0 < g.natDegree := by
      by_contra! hzero
      have hz := Nat.eq_zero_of_le_zero hzero
      exact hnone.1 (by
        rw [eq_C_of_natDegree_eq_zero hz, isUnit_C]
        simpa only [leadingCoeff, hz] using unit_g)
    have hh : 0 < h.natDegree := by
      by_contra! hzero
      have hz := Nat.eq_zero_of_le_zero hzero
      exact hnone.2 (by
        rw [eq_C_of_natDegree_eq_zero hz, isUnit_C]
        simpa only [leadingCoeff, hz] using unit_h)
    have hG : 1 < (g.coeff 0).natAbs := by
      apply one_lt_natAbs_const_of_roots hg
      intro z hz
      apply hr
      rw [hfactor, Polynomial.map_mul, IsRoot, eval_mul, (mem_roots'.mp hz).2, zero_mul]
    have hH : 1 < (h.coeff 0).natAbs := by
      apply one_lt_natAbs_const_of_roots hh
      intro z hz
      apply hr
      rw [hfactor, Polynomial.map_mul, IsRoot, eval_mul, (mem_roots'.mp hz).2, mul_zero]
    have hmult_nat : (g.coeff 0).natAbs * (h.coeff 0).natAbs = (f.coeff 0).natAbs := by
      have hf0 : g.coeff 0 * h.coeff 0 = f.coeff 0 := by
        change constantCoeff g * constantCoeff h = constantCoeff f
        rw [← map_mul, ← hfactor]
      rw [← Int.natAbs_mul, hf0]
    have hdiv : (g.coeff 0).natAbs ∣ (f.coeff 0).natAbs := ⟨_, hmult_nat.symm⟩
    rcases (Nat.dvd_prime hc).mp hdiv with hone | hprime
    · omega
    · have hlo : (g.coeff 0).natAbs*2 ≤ (g.coeff 0).natAbs * (h.coeff 0).natAbs :=
        Nat.mul_le_mul_left _ hH
      omega

private theorem trinomial_monic {a b : ℕ} (hab : b < a) :
    Monic ((X : ℤ[X])^a-X^b+C 2) := by
  rw [sub_eq_add_neg, add_assoc]
  apply (monic_X_pow a).add_of_left
  rw [degree_X_pow]
  apply (degree_add_le _ _).trans_lt
  rw [degree_neg, degree_X_pow, max_lt_iff]
  exact ⟨WithBot.coe_lt_coe.mpr hab, degree_C_le.trans_lt (by exact_mod_cast (show 0 < a by omega))⟩

/-- The trinomial with exponents \(a>b>0\) and \(b\mid a\) is irreducible,
including the forms obtained by substituting a power into \(X^k-X+2\). -/
theorem trinomial_irreducible_int {a b : ℕ} (hb : 0 < b) (hab : b < a) (hd : b ∣ a) :
    Irreducible ((X : ℤ[X])^a-X^b+C 2) := by
  apply irreducible_of_prime_const_of_roots (trinomial_monic hab)
  · simpa [coeff_X_pow, show 0 ≠ a by omega, Nat.ne_of_lt hb] using Nat.prime_two
  · intro z hz
    apply trinomial_root_norm_gt_one hd
    simpa [Polynomial.IsRoot] using hz

/-- The same result over the rational numbers. -/
theorem trinomial_irreducible_rat {a b : ℕ} (hb : 0 < b) (hab : b < a) (hd : b ∣ a) :
    Irreducible ((X : ℚ[X])^a-X^b+C 2) := by
  have hc : C (2 : ℚ) = 2 := map_ofNat C 2
  rw [hc]
  simpa using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (trinomial_monic hab).isPrimitive).mp
    (trinomial_irreducible_int hb hab hd)

/-- Evaluation at the corresponding power of two gives twice the residual gap. -/
theorem trinomial_eval_eq_double_gap {n k r : ℕ} (hr : r ≤ n) (hk : 1 ≤ k) :
    ((X : ℤ[X])^(2^r*k)-X^(2^r)+C 2).eval ((2 : ℤ)^(2^(n-r))) =
      2 * (OMA.S_oeis_a369375.D n (2^n*k-1) : ℤ) := by
  have hN : 0 < 2^n := Nat.two_pow_pos _
  have hP : 2^(n-r)*2^r = (2 : ℕ)^n := by rw [← pow_add, Nat.sub_add_cancel hr]
  have hB : 2^n ≤ 2^n*k := by simpa using Nat.mul_le_mul_left (2^n) hk
  have hle : (2 : ℤ)^(2^n-1) ≤ 2^(2^n*k-1) :=
    pow_le_pow_right₀ (by decide) (Nat.sub_le_sub_right hB 1)
  rw [OMA.S_oeis_a369375.D, Int.natCast_natAbs, abs_of_nonpos (by omega)]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C, ← pow_mul, ← Nat.mul_assoc, hP]
  have hpow : (2 : ℤ)^(2^n) = 2*2^(2^n-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_comm]
  have hpow' : (2 : ℤ)^(2^n*k) = 2*2^(2^n*k-1) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel (hN.trans_le hB), pow_succ, mul_comm]
  rw [hpow, hpow']
  ring

/-- The gap polynomial stays irreducible after substituting any power \(X^{2^r}\). -/
theorem gap_trinomial_irreducible (k r : ℕ) (hk : 2 ≤ k) :
    Irreducible ((X : ℚ[X])^(2^r*k)-X^(2^r)+C 2) := by
  apply trinomial_irreducible_rat (Nat.two_pow_pos r) _ (dvd_mul_right _ _)
  calc
    2^r = 2^r*1 := (Nat.mul_one _).symm
    _ < 2^r*k := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

section PeriodicBatch

open OMA.S_oeis_a369375

private def fourthOrbit {R : Type*} [Monoid R] (a : R) : ℕ → R
  | 0 => a
  | j+1 => fourthOrbit a j ^ 4

private theorem fourthOrbit_add {R : Type*} [Monoid R] (a : R) (r s : ℕ) :
    fourthOrbit a (r+s) = fourthOrbit (fourthOrbit a r) s := by
  induction s with
  | zero => simp [fourthOrbit]
  | succ s ih => rw [Nat.add_succ, fourthOrbit, fourthOrbit, ih]

private theorem fourthOrbit_mod {R : Type*} [Monoid R] (a : R) {P : ℕ}
    (hP : fourthOrbit a P = a) (r : ℕ) :
    fourthOrbit a r = fourthOrbit a (r%P) := by
  have hmul (q : ℕ) : fourthOrbit a (P*q) = a := by
    induction q with
    | zero => simp [fourthOrbit]
    | succ q ih => rw [Nat.mul_succ, fourthOrbit_add, ih, hP]
  have hdec : r = P*(r/P)+r%P := by
    rw [Nat.add_comm, Nat.mod_add_div]
  conv_lhs => rw [hdec, fourthOrbit_add, hmul]

private theorem fourthOrbit_index {R : Type*} [Monoid R] (a : R) (r : ℕ) :
    fourthOrbit (a^64) r = a^(2^(6+2*r)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hExp : 2^(6+2*(r+1)) = (2 : ℕ)^(6+2*r)*4 := by
      rw [show 6+2*(r+1) = (6+2*r)+2 by omega, pow_add]
      rfl
    rw [fourthOrbit, ih, ← pow_mul, hExp]

private theorem periodic_gap_divisor (p P c d r k : ℕ)
    (hp : p.Coprime 2) (hk : 1 ≤ k) (hc : r%P = c) (hd : k%d = 4)
    (hP : fourthOrbit ((2 : ZMod p)^64) P = (2 : ZMod p)^64)
    (horder : (fourthOrbit ((2 : ZMod p)^64) c)^d = 1)
    (hzero : (fourthOrbit ((2 : ZMod p)^64) c)^4 -
      fourthOrbit ((2 : ZMod p)^64) c + 2 = 0) :
    p ∣ D (6+2*r) (2^(6+2*r)*k-1) := by
  let b := fourthOrbit ((2 : ZMod p)^64) c
  have hb : (2 : ZMod p)^(2^(6+2*r)) = b := by
    rw [← fourthOrbit_index, fourthOrbit_mod _ hP, hc]
  have hpow : b^k = b^4 := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, horder, one_pow, mul_one, hd]
  have he := congrArg (fun z : ℤ => (z : ZMod p))
    (trinomial_eval_eq_double_gap (n := 6+2*r) (k := k) (r := 0) (Nat.zero_le _) hk)
  simp only [Nat.sub_zero, pow_zero, one_mul, eval_add, eval_sub, eval_pow, eval_X,
    eval_C, pow_one, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_mul, Int.cast_natCast, hb] at he
  have hz : (2 : ZMod p) * (D (6+2*r) (2^(6+2*r)*k-1) : ZMod p) = 0 := by
    rw [← he, hpow]
    exact hzero
  have hdvd : p ∣ 2 * D (6+2*r) (2^(6+2*r)*k-1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hz)
  exact hp.dvd_of_dvd_mul_left hdvd

private theorem gap_gt_15121 (n k : ℕ) (hn : 5 < n) (hk : 2 ≤ k) :
    15121 < D n (2^n*k-1) := by
  have hT : 64 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  have hM : 2^n-1+1 ≤ 2^n*k-1 := by
    have h := Nat.mul_le_mul_left (2^n) hk
    omega
  have hA : (2 : ℤ)^14 ≤ 2^(2^n-1) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have hB : (2 : ℤ)^(2^n-1+1) ≤ 2^(2^n*k-1) :=
    pow_le_pow_right₀ (by decide) hM
  rw [pow_succ] at hB
  norm_num at hA
  have hl := neg_le_abs ((2 : ℤ)^(2^n-1)-1-2^(2^n*k-1))
  have hlt : (15121 : ℤ) < |(2 : ℤ)^(2^n-1)-1-2^(2^n*k-1)| := by omega
  rw [← Int.natCast_natAbs] at hlt
  exact_mod_cast hlt

/-- For multipliers congruent to 4 modulo 945, only even index classes 18
and 30 modulo 36 can have prime gaps. -/
theorem prime_gap_k_mod945_four {n k : ℕ} (hn : 5 < n) (he : Even n) (hk : 2 ≤ k)
    (h4 : k % 945 = 4) (hprime : (D n (2^n*k-1)).Prime) :
    n%36 = 18 ∨ n%36 = 30 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = 6+2*r := by
    obtain ⟨t, ht⟩ := he
    exact ⟨t-3, by omega⟩
  have hsize := gap_gt_15121 (6+2*r) k hn hk
  have reduce {d : ℕ} (hd : d ∣ 945) (h4d : 4 < d) : k%d = 4 := by
    calc
      _ = k%945%d := (Nat.mod_mod_of_dvd _ hd).symm
      _ = 4 := by rw [h4, Nat.mod_eq_of_lt h4d]
  by_contra! hx
  have hexclude (p : ℕ) (hp : 1 < p) (hle : p ≤ 15121)
      (h : p ∣ D (6+2*r) (2^(6+2*r)*k-1)) : False :=
    Nat.not_prime_of_dvd_of_lt h hp (hle.trans_lt hsize) hprime
  by_cases h2 : r%2 = 1
  · exact hexclude 41 (by decide) (by decide) (periodic_gap_divisor 41 2 1 5 r k
      (by decide) (by omega) h2 (reduce (by decide) (by decide))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  by_cases h3 : r%3 = 2
  · exact hexclude 127 (by decide) (by decide) (periodic_gap_divisor 127 3 2 7 r k
      (by decide) (by omega) h3 (reduce (by decide) (by decide))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  by_cases h6 : r%6 = 4
  · exact hexclude 181 (by decide) (by decide) (periodic_gap_divisor 181 6 4 45 r k
      (by decide) (by omega) h6 (reduce (by decide) (by decide))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hzero : r%6 = 0 := by omega
  have hmod6 : (r%18)%6 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide), hzero]
  have hcases : r%18 = 0 ∨ r%18 = 6 ∨ r%18 = 12 := by omega
  have h18 : r%18 = 0 := by
    rcases hcases with h | h | h
    · exact h
    · have hnmod : (6+2*r)%36 = 18 := by omega
      exact (hx.1 hnmod).elim
    · have hnmod : (6+2*r)%36 = 30 := by omega
      exact (hx.2 hnmod).elim
  exact hexclude 15121 (by decide) (by decide) (periodic_gap_divisor 15121 18 0 135 r k
    (by decide) (by omega) h18 (reduce (by decide) (by decide))
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Five fixed primes eliminate all but twelve even index classes modulo 252
for multipliers congruent to 4 modulo 6615. -/
theorem prime_gap_k_mod6615_four {n k : ℕ} (hn : 5 < n) (he : Even n) (hk : 2 ≤ k)
    (h4 : k % 6615 = 4) (hprime : (D n (2^n*k-1)).Prime) :
    (n%36 = 18 ∨ n%36 = 30) ∧ ((n-6)/2)%42 ≠ 30 := by
  have h945 : k%945 = 4 := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 945 ∣ 6615), h4]
  refine ⟨prime_gap_k_mod945_four hn he hk h945 hprime, ?_⟩
  intro h
  obtain ⟨r, rfl⟩ : ∃ r, n = 6+2*r := by
    obtain ⟨t, ht⟩ := he
    exact ⟨t-3, by omega⟩
  have h245 : k%245 = 4 := by
    rw [← Nat.mod_mod_of_dvd k (by decide : 245 ∣ 6615), h4]
  have hdvd := periodic_gap_divisor 1471 42 30 245 r k
    (by decide) (by omega) (by
      have hstep : (6+2*r-6)/2 = r := by omega
      simpa only [hstep] using h) h245
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hsize := gap_gt_15121 (6+2*r) k hn hk
  exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) (by omega) hprime

/-- Checked count of residual even index classes in one period. -/
theorem remaining_k_mod6615_classes :
    ((List.range 126).filter
      (fun r => ((6+2*r)%36 == 18 || (6+2*r)%36 == 30) && r%42 != 30)) =
        [6, 12, 24, 42, 48, 60, 66, 78, 84, 96, 102, 120] := by decide +kernel

end PeriodicBatch

end A369375

#print axioms A369375.trinomial_irreducible_int
#print axioms A369375.trinomial_irreducible_rat
#print axioms A369375.trinomial_eval_eq_double_gap
#print axioms A369375.gap_trinomial_irreducible
#print axioms A369375.prime_gap_k_mod945_four
#print axioms A369375.prime_gap_k_mod6615_four
#print axioms A369375.remaining_k_mod6615_classes
