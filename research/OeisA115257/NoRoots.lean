import FormalConjectures.OEIS.«115257»
import Mathlib

/-!
# No rational roots of the A115257 polynomials above degree one

The coefficient and tail argument follows the partial result of @LDJAI on Left to Solve.
The finite checks use exact integer Horner evaluation.
-/

namespace A115257NoRoots

open Polynomial Finset
open OeisA115257 (polyP polyQ)

/-- Use an integral presentation for the coefficients of both families. -/
def coefficient (q : Bool) (n : ℕ) : ℕ :=
  if q then n.centralBinom * (n.centralBinom / (n + 1)) else n.centralBinom ^ 2

theorem coefficient_Q (n : ℕ) :
    (coefficient true n : ℚ) = (n.centralBinom : ℚ)^2 / ((n : ℚ) + 1) := by
  have hmul : (n.centralBinom / (n + 1)) * (n + 1) = n.centralBinom :=
    Nat.div_mul_cancel n.succ_dvd_centralBinom
  have hdiv : ((n.centralBinom / (n+1) : ℕ) : ℚ) =
      (n.centralBinom : ℚ) / ((n : ℚ) + 1) := by
    apply (eq_div_iff (by positivity)).mpr
    exact_mod_cast hmul
  simp [coefficient, hdiv, pow_two, mul_div_assoc]

theorem coefficient_pos (q : Bool) (n : ℕ) : 0 < coefficient q n := by
  have hn := Nat.centralBinom_pos n
  cases q
  · simp [coefficient, pow_pos hn]
  · simp only [coefficient, if_true]
    have h : 0 < n.centralBinom / (n + 1) := by
      have hprod := Nat.div_mul_cancel n.succ_dvd_centralBinom
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at hprod
      omega
    exact Nat.mul_pos hn h

def reciprocalStep (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

def ratio (q : Bool) (n : ℕ) : ℚ :=
  4 * (2 - reciprocalStep n)^2 *
    (if q then 1 - reciprocalStep (n+1) else 1)

theorem reciprocalStep_pos (n : ℕ) : 0 < reciprocalStep n := by
  unfold reciprocalStep
  positivity

theorem reciprocalStep_le_one (n : ℕ) : reciprocalStep n ≤ 1 := by
  unfold reciprocalStep
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℚ) n]

theorem reciprocalStep_antitone : Antitone reciprocalStep := by
  intro a b hab
  unfold reciprocalStep
  apply one_div_le_one_div_of_le (by positivity)
  have h : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  linarith

theorem ratio_mono (q : Bool) : Monotone (ratio q) := by
  intro a b hab
  have hmain : 4 * (2 - reciprocalStep a)^2 ≤ 4 * (2 - reciprocalStep b)^2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by linarith [reciprocalStep_le_one a])
    linarith [reciprocalStep_antitone hab]
  cases q
  · simpa [ratio] using hmain
  · simp only [ratio, if_true]
    apply mul_le_mul hmain
    · have h := reciprocalStep_antitone (Nat.add_le_add_right hab 1)
      linarith
    · linarith [reciprocalStep_le_one (a+1)]
    · positivity

theorem ratio_le_limit (q : Bool) (n : ℕ) : ratio q n < 16 := by
  have hbase : 4 * (2 - reciprocalStep n)^2 < 16 := by
    have hlt : 2 - reciprocalStep n < 2 := by linarith [reciprocalStep_pos n]
    have hn : 0 ≤ 2 - reciprocalStep n := by linarith [reciprocalStep_le_one n]
    have h := pow_lt_pow_left₀ hlt hn two_ne_zero
    norm_num at h ⊢
    linarith
  cases q
  · simpa [ratio] using hbase
  · simp only [ratio, if_true]
    apply lt_of_le_of_lt _ hbase
    simpa using
      mul_le_mul_of_nonneg_left (show 1 - reciprocalStep (n+1) ≤ 1 by
        linarith [reciprocalStep_pos (n+1)]) (by positivity : 0 ≤ 4 * (2 - reciprocalStep n)^2)

theorem ratio_succ (q : Bool) (n : ℕ) :
    (coefficient q (n + 1) : ℚ) = (coefficient q n : ℚ) * ratio q n := by
  have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hnext : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  have hbinom :
      ((n : ℚ) + 1) * ((n+1).centralBinom : ℚ) =
        2 * (2*(n : ℚ)+1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hcb :
      ((n+1).centralBinom : ℚ) = (n.centralBinom : ℚ) * (2 * (2 - reciprocalStep n)) := by
    apply (eq_of_sub_eq_zero)
    unfold reciprocalStep
    field_simp [ne_of_gt hn]
    linear_combination hbinom
  cases q
  · simp only [coefficient, Bool.false_eq_true, if_false, Nat.cast_pow, ratio, mul_one, hcb]
    ring
  · simp only [coefficient_Q, Nat.cast_add, Nat.cast_one, hcb, ratio, if_true,
      reciprocalStep]
    field_simp [ne_of_gt hn, ne_of_gt hnext]
    ring

/-- Alternating partial sum of a sequence of already scaled coefficients. -/
def altern (b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), (-1 : ℚ)^k * b k

theorem altern_succ (b : ℕ → ℚ) (n : ℕ) :
    altern b (n+1) = altern b n + (-1 : ℚ)^(n+1) * b (n+1) := by
  simp [altern, sum_range_succ]

theorem altern_even_step (b : ℕ → ℚ) (m : ℕ) :
    altern b (2*(m+1)) = altern b (2*m) - b (2*m+1) + b (2*m+2) := by
  rw [show 2*(m+1) = (2*m+1)+1 by omega, altern_succ, altern_succ]
  simp [pow_succ, pow_mul, sub_eq_add_neg]

theorem altern_odd_step (b : ℕ → ℚ) (m : ℕ) :
    altern b (2*(m+1)+1) = altern b (2*m+1) + b (2*m+2) - b (2*m+3) := by
  rw [show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega, altern_succ, altern_succ]
  simp [pow_succ, pow_mul, sub_eq_add_neg]

theorem altern_even_bound (b : ℕ → ℚ)
    (hcvx : ∀ k, 2 * b (k+1) ≤ b k + b (k+2)) (m : ℕ) :
    b 0 + b (2*m) ≤ 2 * altern b (2*m) := by
  induction m with
  | zero => simp [altern]; ring_nf; rfl
  | succ m ih =>
    rw [altern_even_step, show 2*(m+1) = 2*m+2 by omega]
    linarith [hcvx (2*m)]

def scaled (q : Bool) (r : ℚ) (k : ℕ) : ℚ :=
  (coefficient q k : ℚ) / r^k

theorem scaled_pos (q : Bool) {r : ℚ} (hr : 0 < r) (k : ℕ) : 0 < scaled q r k := by
  unfold scaled
  exact div_pos (by exact_mod_cast coefficient_pos q k) (pow_pos hr _)

theorem scaled_succ (q : Bool) (r : ℚ) (k : ℕ) :
    scaled q r (k+1) = scaled q r k * (ratio q k / r) := by
  unfold scaled
  rw [ratio_succ, pow_succ]
  ring

theorem ratio_nonneg (q : Bool) (k : ℕ) : 0 ≤ ratio q k := by
  unfold ratio
  have h := reciprocalStep_le_one (k+1)
  cases q <;> simp only [if_true, Bool.false_eq_true, if_false] <;> positivity

theorem scaled_convex (q : Bool) {r : ℚ} (hr : 0 < r) (k : ℕ) :
    2 * scaled q r (k+1) ≤ scaled q r k + scaled q r (k+2) := by
  let a := scaled q r k
  let u := ratio q k / r
  let v := ratio q (k+1) / r
  have ha : 0 ≤ a := (scaled_pos q hr k).le
  have hu : 0 ≤ u := div_nonneg (ratio_nonneg q k) hr.le
  have huv : u ≤ v := div_le_div_of_nonneg_right (ratio_mono q (Nat.le_succ k)) hr.le
  have h1 : 2 * (a*u) ≤ a + (a*u)*u := by
    nlinarith [mul_nonneg ha (sq_nonneg (u-1))]
  have h2 : (a*u)*u ≤ (a*u)*v := mul_le_mul_of_nonneg_left huv (mul_nonneg ha hu)
  rw [show k+2 = (k+1)+1 by omega, scaled_succ q r (k+1), scaled_succ q r k]
  change 2 * (a*u) ≤ a + (a*u)*v
  linarith

theorem even_nonzero (q : Bool) {r : ℚ} (hr : 0 < r) (m : ℕ) :
    0 < altern (scaled q r) (2*m) := by
  linarith [altern_even_bound (scaled q r) (scaled_convex q hr) m,
    scaled_pos q hr 0, scaled_pos q hr (2*m)]


theorem scaled_decreases (q : Bool) {r : ℚ} (hr : 16 ≤ r) (k : ℕ) :
    scaled q r (k+1) < scaled q r k := by
  have hr0 : 0 < r := by linarith
  have hrate : ratio q k / r < 1 := by
    rw [div_lt_iff₀ hr0, one_mul]
    exact (ratio_le_limit q k).trans_le hr
  rw [scaled_succ]
  simpa using mul_lt_mul_of_pos_left hrate (scaled_pos q hr0 k)

theorem odd_at_large_den (q : Bool) {r : ℚ} (hr : 16 ≤ r) (m : ℕ) :
    0 < altern (scaled q r) (2*m+1) := by
  induction m with
  | zero =>
    simp [altern, sum_range_succ]
    linarith [scaled_decreases q hr 0]
  | succ m ih =>
    rw [altern_odd_step]
    linarith [scaled_decreases q hr (2*m+2)]

theorem ratio_at_192 (q : Bool) : 15 < ratio q 192 := by
  cases q <;> norm_num [ratio, reciprocalStep]

theorem odd_tail_step (q : Bool) {r : ℚ} (hr0 : 0 < r) (hr : r ≤ 15)
    (m : ℕ) (hm : 95 ≤ m) :
    altern (scaled q r) (2*(m+1)+1) < altern (scaled q r) (2*m+1) := by
  have hrate : 1 < ratio q (2*m+2) / r := by
    rw [lt_div_iff₀ hr0, one_mul]
    exact hr.trans_lt ((ratio_at_192 q).trans_le (ratio_mono q (by omega)))
  have hinc : scaled q r (2*m+2) < scaled q r (2*m+3) := by
    rw [show 2*m+3 = (2*m+2)+1 by omega, scaled_succ q r (2*m+2)]
    simpa using mul_lt_mul_of_pos_left hrate (scaled_pos q hr0 (2*m+2))
  rw [altern_odd_step]
  linarith

theorem odd_tail_negative (q : Bool) {r : ℚ} (hr0 : 0 < r) (hr : r ≤ 15)
    (hbase : altern (scaled q r) 191 < 0) (m : ℕ) (hm : 95 ≤ m) :
    altern (scaled q r) (2*m+1) < 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction s with
  | zero => simpa using hbase
  | succ s ih =>
    rw [show 95 + (s + 1) = (95+s)+1 by omega]
    exact (odd_tail_step q hr0 hr (95+s) (by omega)).trans (ih (by omega))

/-- Compute the integer coefficient in one central-binomial recurrence step. -/
def fastBinom : ℕ → ℕ
  | 0 => 1
  | k+1 => (2 * (2*k+1) * fastBinom k) / (k+1)

theorem fastBinom_eq (k : ℕ) : fastBinom k = k.centralBinom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fastBinom, ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left]
    omega

def fastCoeff (q : Bool) (k : ℕ) : ℕ :=
  if q then fastBinom k * (fastBinom k / (k+1)) else fastBinom k ^ 2

theorem fastCoeff_eq (q : Bool) (k : ℕ) : fastCoeff q k = coefficient q k := by
  simp [fastCoeff, coefficient, fastBinom_eq]

/-- The evaluation at -1/r multiplied by r^n, with all arithmetic integral. -/
def horner (q : Bool) (r : ℕ) : ℕ → ℤ
  | 0 => fastCoeff q 0
  | n+1 => (r : ℤ) * horner q r n + (-1 : ℤ)^(n+1) * (fastCoeff q (n+1) : ℤ)

theorem horner_eq (q : Bool) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (horner q r n : ℚ) = (r : ℚ)^n * altern (scaled q r) n := by
  have hx : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  induction n with
  | zero => simp [horner, fastCoeff_eq, altern, scaled]
  | succ n ih =>
    rw [horner, altern_succ, scaled, Int.cast_add, Int.cast_mul, Int.cast_mul, ih]
    push_cast
    rw [fastCoeff_eq]
    field_simp
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem horner_small (q : Bool) (r : Fin 15) :
    ∀ m : Fin 95, horner q (r.val+1) (2*(m.val+1)+1) ≠ 0 := by
  cases q <;> fin_cases r <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem horner_191_negative (q : Bool) :
    ∀ r : Fin 15, horner q (r.val+1) 191 < 0 := by
  cases q <;> decide +kernel

theorem odd_nonzero (q : Bool) (r : ℕ) (hr : 0 < r) (m : ℕ) (hm : 1 ≤ m) :
    altern (scaled q (r : ℚ)) (2*m+1) ≠ 0 := by
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  by_cases hbig : 16 ≤ r
  · exact ne_of_gt (odd_at_large_den q (by exact_mod_cast hbig) m)
  · let i : Fin 15 := ⟨r-1, by omega⟩
    have hi : i.val+1 = r := by dsimp [i]; omega
    by_cases hsmall : m ≤ 95
    · let j : Fin 95 := ⟨m-1, by omega⟩
      have hj : j.val+1 = m := by dsimp [j]; omega
      have hh := horner_small q i j
      rw [hi, hj] at hh
      intro h
      have hz : (horner q r (2*m+1) : ℚ) = 0 := by rw [horner_eq q hr, h, mul_zero]
      exact hh (by exact_mod_cast hz)
    · have hb := horner_191_negative q i
      rw [hi] at hb
      have hneg : (horner q r 191 : ℚ) < 0 := by exact_mod_cast hb
      rw [horner_eq q hr] at hneg
      have hs : altern (scaled q (r : ℚ)) 191 < 0 := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonneg (pow_nonneg hrQ.le _) h)) hneg
      exact ne_of_lt (odd_tail_negative q hrQ (by exact_mod_cast (show r ≤ 15 by omega))
        hs m (by omega))


/-- An integral polynomial that maps to the corresponding OEIS polynomial. -/
noncomputable def integralPoly (q : Bool) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (n+1), C (coefficient q k : ℤ) * X^k

noncomputable def family (q : Bool) (n : ℕ) : Polynomial ℚ :=
  if q then polyQ n else polyP n

theorem family_eq (q : Bool) (n : ℕ) :
    family q n = ∑ k ∈ range (n+1), C (coefficient q k : ℚ) * X^k := by
  cases q
  · simp [family, polyP, coefficient]
  · simp [family, polyQ, coefficient_Q]

theorem family_eval (q : Bool) (n : ℕ) (x : ℚ) :
    (family q n).eval x = ∑ k ∈ range (n+1), (coefficient q k : ℚ) * x^k := by
  rw [family_eq, eval_finsetSum]
  simp

theorem integralPoly_eval (q : Bool) (n : ℕ) (x : ℚ) :
    aeval x (integralPoly q n) = (family q n).eval x := by
  simp [integralPoly, family_eval]

theorem integralPoly_constant (q : Bool) (n : ℕ) :
    (integralPoly q n).coeff 0 = 1 := by
  rw [integralPoly, finsetSum_coeff, sum_eq_single 0]
  · cases q <;> simp [coefficient]
  · intro k _ hk
    simp [coeff_X_pow, Ne.symm hk]
  · intro h
    exact (h (mem_range.mpr (Nat.succ_pos n))).elim

theorem family_coeff (q : Bool) (n j : ℕ) :
    (family q n).coeff j = if j ≤ n then (coefficient q j : ℚ) else 0 := by
  rw [family_eq, finsetSum_coeff]
  by_cases hj : j ≤ n
  · rw [if_pos hj, sum_eq_single j]
    · simp [coeff_X_pow]
    · intro k _ hk
      simp [coeff_X_pow, Ne.symm hk]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  · rw [if_neg hj]
    apply sum_eq_zero
    intro k hk
    have h : k ≠ j := by
      have := mem_range.mp hk
      omega
    simp [coeff_X_pow, Ne.symm h]

theorem family_degree (q : Bool) (n : ℕ) : (family q n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    simp [family_coeff, Nat.not_le_of_gt hk]
  · rw [family_coeff, if_pos le_rfl]
    exact_mod_cast Nat.ne_of_gt (coefficient_pos q n)

theorem eval_nonnegative_input_pos (q : Bool) (n : ℕ) {x : ℚ} (hx : 0 ≤ x) :
    0 < (family q n).eval x := by
  rw [family_eval]
  apply sum_pos'
  · intro k _
    exact mul_nonneg (by positivity) (pow_nonneg hx _)
  · exact ⟨0, mem_range.mpr (by omega), by simpa using (show (0 : ℚ) <
        (coefficient q 0 : ℚ) by exact_mod_cast coefficient_pos q 0)⟩

theorem eval_eq_altern (q : Bool) (n : ℕ) (r : ℚ) :
    (family q n).eval (-1/r) = altern (scaled q r) n := by
  rw [family_eval, altern]
  apply sum_congr rfl
  intro i _
  rw [div_pow, scaled]
  ring

theorem root_as_negative_unit_fraction (q : Bool) (n : ℕ) {x : ℚ}
    (hroot : (family q n).IsRoot x) : ∃ r : ℕ, 0 < r ∧ x = -1 / (r : ℚ) := by
  have hxneg : x < 0 := by
    by_contra! h
    exact (ne_of_gt (eval_nonnegative_input_pos q n h)) hroot
  have heval : aeval x (integralPoly q n) = 0 := by
    rw [integralPoly_eval]
    exact hroot
  let num := IsFractionRing.num ℤ x
  let den := (IsFractionRing.den ℤ x : ℤ)
  have hnum : num ∣ (1 : ℤ) := by
    simpa [integralPoly_constant] using num_dvd_of_is_root heval
  have hunit : |num| = 1 := Int.isUnit_iff_abs_eq.mp (isUnit_of_dvd_one hnum)
  have hnumQ : |(num : ℚ)| = 1 := by exact_mod_cast hunit
  have hden : den ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hdenQ : |(den : ℚ)| = (den.natAbs : ℚ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hrepr : (num : ℚ) / (den : ℚ) = x := IsFractionRing.mk'_num_den' ℤ x
  have h := congrArg abs hrepr
  rw [abs_div, hnumQ, hdenQ, abs_of_neg hxneg] at h
  refine ⟨den.natAbs, Int.natAbs_pos.mpr hden, ?_⟩
  rw [neg_div]
  exact (neg_eq_iff_eq_neg.mpr h).symm

theorem family_no_rational_root (q : Bool) (n : ℕ) (hn : 2 ≤ n) (x : ℚ) :
    ¬ (family q n).IsRoot x := by
  intro h
  obtain ⟨r, hr, rfl⟩ := root_as_negative_unit_fraction q n h
  have hz : (family q n).eval (-1/(r : ℚ)) = 0 := h
  rw [eval_eq_altern] at hz
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : n = 2*m := by omega
    rw [he] at hz
    exact (ne_of_gt (even_nonzero q (by exact_mod_cast hr) m)) hz
  · rw [hm] at hz
    exact odd_nonzero q r hr m (by omega) hz

/-- Both exact polynomials in the OEIS conjecture have no root in Q for n ≥ 2. -/
theorem no_rational_roots (n : ℕ) (hn : 2 ≤ n) (x : ℚ) :
    ¬ (polyP n).IsRoot x ∧ ¬ (polyQ n).IsRoot x := by
  exact ⟨family_no_rational_root false n hn x, family_no_rational_root true n hn x⟩

/-- This settles both polynomials in degrees 1, 2, and 3. -/
theorem irreducible_through_three (n : ℕ) (hn : 1 ≤ n) (h3 : n ≤ 3) :
    Irreducible (polyP n) ∧ Irreducible (polyQ n) := by
  have h (q : Bool) : Irreducible (family q n) := by
    rcases eq_or_lt_of_le hn with he | h2
    · apply irreducible_of_degree_eq_one
      rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos (by simp), family_degree]
      exact he.symm
    · apply irreducible_of_degree_le_three_of_not_isRoot
      · rw [family_degree, mem_Icc]
        exact ⟨hn, h3⟩
      · exact family_no_rational_root q n h2
  exact ⟨h false, h true⟩

end A115257NoRoots

#print axioms A115257NoRoots.no_rational_roots

#print axioms A115257NoRoots.irreducible_through_three

namespace A115257NoRoots

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The number of ones in the binary expansion of a natural number. -/
def binaryWeight (k : ℕ) : ℕ := (Nat.digits 2 k).sum

theorem binaryWeight_double (k : ℕ) : binaryWeight (2*k) = binaryWeight k := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk | hk
  · simp [← hk]
  · simp [binaryWeight, Nat.digits_base_mul (by decide : 1 < 2) hk]

theorem binaryWeight_double_add_one (k : ℕ) : binaryWeight (2*k+1) = 1 + binaryWeight k := by
  unfold binaryWeight
  rw [Nat.add_comm (2*k) 1, Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))]
  rfl

theorem centralBinom_valuation (k : ℕ) : padicValNat 2 k.centralBinom = binaryWeight k := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := k) (n := k)
  have hsum : (Nat.digits 2 (k+k)).sum = (Nat.digits 2 k).sum := by
    rw [← two_mul]
    exact binaryWeight_double k
  rw [hsum, Nat.add_sub_cancel] at h
  simpa [binaryWeight, Nat.centralBinom, two_mul] using h

theorem binaryWeight_pos (k : ℕ) (hk : 0 < k) : 0 < binaryWeight k := by
  rw [← centralBinom_valuation]
  exact one_le_padicValNat_of_dvd (Nat.centralBinom_pos _).ne'
    (Nat.two_dvd_centralBinom_of_one_le hk)

theorem binaryWeight_pow (k : ℕ) : binaryWeight (2^k) = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ', binaryWeight_double, ih]

theorem binaryWeight_at_least_trailing_ones (v k : ℕ) (hd : 2^v ∣ k+1) :
    v ≤ binaryWeight k := by
  induction v generalizing k with
  | zero => omega
  | succ v ih =>
    have hEven : 2 ∣ k+1 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero v)) hd
    have hodd : k = 2*(k/2)+1 := by omega
    obtain ⟨q, hq⟩ := hd
    have hf : 2^v ∣ k/2+1 := by
      refine ⟨q, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      calc
        2*(k/2+1) = k+1 := by omega
        _ = 2^(v+1)*q := hq
        _ = 2*(2^v*q) := by rw [pow_succ]; ring
    conv_rhs => rw [hodd, binaryWeight_double_add_one]
    have h := ih (k/2) hf
    omega

theorem succ_valuation_le_binaryWeight (k : ℕ) : padicValNat 2 (k+1) ≤ binaryWeight k := by
  apply binaryWeight_at_least_trailing_ones
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero k)).2 le_rfl

theorem P_valuation (k : ℕ) : padicValNat 2 (coefficient false k) = 2 * binaryWeight k := by
  simp [coefficient, padicValNat.pow, centralBinom_valuation]

theorem Q_valuation_add (k : ℕ) :
    padicValNat 2 (coefficient true k) + padicValNat 2 (k+1) = 2 * binaryWeight k := by
  have h : coefficient true k * (k+1) = k.centralBinom^2 := by
    simp [coefficient, mul_assoc, Nat.div_mul_cancel k.succ_dvd_centralBinom, pow_two]
  rw [← padicValNat.mul (coefficient_pos true k).ne' (Nat.succ_ne_zero k), h,
    padicValNat.pow, centralBinom_valuation]

theorem Q_divisible_four (k : ℕ) (hk : 2 ≤ k) : 4 ∣ coefficient true k := by
  change 2^2 ∣ coefficient true k
  rw [padicValNat_dvd_iff_le (coefficient_pos true k).ne']
  have hh := Q_valuation_add k
  have hones := succ_valuation_le_binaryWeight k
  have hw := binaryWeight_pos k (by omega)
  by_cases h1 : padicValNat 2 (k+1) = 1
  · have hev := dvd_of_one_le_padicValNat (p := 2) (show 1 ≤ padicValNat 2 (k+1) by omega)
    have ho : k = 2*(k/2)+1 := by omega
    have hs : (2 : ℕ) ≤ binaryWeight k := by
      conv_rhs => rw [ho, binaryWeight_double_add_one]
      have hhalf := binaryWeight_pos (k/2) (by omega)
      omega
    omega
  · omega

theorem P_valuation_at_pow (s : ℕ) :
    padicValNat 2 (coefficient false (2^s)) = 2 := by
  rw [P_valuation, binaryWeight_pow]

theorem Q_valuation_at_pow (s : ℕ) (hs : 0 < s) :
    padicValNat 2 (coefficient true (2^s)) = 2 := by
  have hp : 2 ∣ 2^s := dvd_pow_self 2 hs.ne'
  have hn : ¬ 2 ∣ 2^s+1 := by omega
  have h := Q_valuation_add (2^s)
  rw [padicValNat.eq_zero_of_not_dvd hn, binaryWeight_pow] at h
  simpa using h

theorem Q_valuation_at_pow_add_one (s : ℕ) (hs : 2 ≤ s) :
    padicValNat 2 (coefficient true (2^s+1)) = 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hpow : (2:ℕ)^(2+j) = 4*2^j := by rw [pow_add]; norm_num
  have hhalf : (2:ℕ)^(2+j)+1 = 2*(2^(1+j))+1 := by
    rw [hpow, pow_add]
    ring
  have hw : binaryWeight (2^(2+j)+1) = 2 := by
    rw [hhalf, binaryWeight_double_add_one, binaryWeight_pow]
  have hstep : (2:ℕ)^(2+j)+1+1 = 2*(2*2^j+1) := by rw [hpow]; ring
  have hsec : padicValNat 2 (2^(2+j)+1+1) = 1 := by
    rw [hstep, padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by positivity),
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2*2^j+1 by omega)]
    simp
  have h := Q_valuation_add (2^(2+j)+1)
  rw [hsec, hw] at h
  omega

end A115257NoRoots

#print axioms A115257NoRoots.Q_divisible_four
#print axioms A115257NoRoots.Q_valuation_at_pow_add_one

namespace A115257NoRoots

open Polynomial

abbrev modTwo : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

private theorem monic_dvd_power_of_X {A : Polynomial (ZMod 2)} (hA : A.Monic) (n : ℕ)
    (hdiv : A ∣ X^n) : A = X^A.natDegree := by
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) n).mp hdiv
  have he := eq_of_monic_of_associated hA (monic_X_pow i) hi
  rw [he, natDegree_X_pow]

private theorem decompose_at_two {A : Polynomial ℤ} (hA : A.Monic) (n : ℕ)
    (hdiv : A.map modTwo ∣ X^n) :
    ∃ U, A = X^A.natDegree + C 2 * U := by
  have hmod := monic_dvd_power_of_X (hA.map modTwo) n hdiv
  rw [hA.natDegree_map] at hmod
  have hz : (A-X^A.natDegree).map modTwo = 0 := by simp [hmod]
  have hd : C (2:ℤ) ∣ A-X^A.natDegree := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    change modTwo ((A-X^A.natDegree).coeff i) = 0
    simpa only [coeff_map, coeff_zero] using
      congrArg (fun p : Polynomial (ZMod 2) => p.coeff i) hz
  obtain ⟨U, hU⟩ := hd
  exact ⟨U, by linear_combination hU⟩

private theorem square_odd_coeff (u : Polynomial (ZMod 2)) (j : ℕ) (hj : ¬ 2 ∣ j) :
    (u^2).coeff j = 0 := by
  rw [← map_frobenius_expand 2 u, coeff_map, coeff_expand (by decide), if_neg hj, map_zero]

private theorem equal_half_factors {F H A B : Polynomial ℤ} {m : ℕ} {c : ℤ}
    (hm : 2 ≤ m) (hdeg : F.natDegree = 2*m)
    (hshape : F = X^(2*m) + C (2*c)*X^(2*m-1) + C 4*H)
    (hconst : ¬ (8:ℤ) ∣ F.coeff 0)
    (hA : A.Monic) (hB : B.Monic) (hprod : A*B = F)
    (ha : A.natDegree ≠ 0) (hb : B.natDegree ≠ 0) :
    ∃ U V : Polynomial ℤ, A.natDegree = m ∧ B.natDegree = m ∧
      A = X^m + C 2*U ∧ B = X^m + C 2*V ∧
      (¬ (2:ℤ) ∣ U.coeff 0) ∧ (¬ (2:ℤ) ∣ V.coeff 0) ∧
      X^m*(U+V) + C 2*(U*V) = C c*X^(2*m-1) + C 2*H := by
  let a := A.natDegree
  let b := B.natDegree
  have hsumdeg : a+b = 2*m := by rw [← hdeg, ← hprod, hA.natDegree_mul hB]
  have h2 : modTwo 2 = 0 := by decide
  have h4 : modTwo 4 = 0 := by decide
  have h2c : modTwo (2*c) = 0 := by rw [map_mul, h2, zero_mul]
  have hredF : F.map modTwo = X^(2*m) := by
    rw [hshape]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      h2c, h4, C_0, zero_mul, add_zero]
  obtain ⟨U, hU⟩ := decompose_at_two hA (2*m)
    (hredF ▸ map_dvd modTwo ⟨B, hprod.symm⟩)
  obtain ⟨V, hV⟩ := decompose_at_two hB (2*m) (hredF ▸
    map_dvd modTwo ⟨A, by rw [mul_comm B A, hprod]⟩)
  change A = X^a + C 2 * U at hU
  change B = X^b + C 2 * V at hV
  change a ≠ 0 at ha
  change b ≠ 0 at hb
  have hU0V0 : F.coeff 0 = 4 * (U.coeff 0 * V.coeff 0) := by
    rw [← hprod, mul_coeff_zero, hU, hV]
    simp [coeff_add, coeff_X_pow, Ne.symm ha, Ne.symm hb]
    ring
  have hOddU : ¬ (2:ℤ) ∣ U.coeff 0 := by
    rintro ⟨z, hz⟩
    apply hconst
    refine ⟨z * V.coeff 0, ?_⟩
    rw [hU0V0, hz]
    ring
  have hOddV : ¬ (2:ℤ) ∣ V.coeff 0 := by
    rintro ⟨z, hz⟩
    apply hconst
    refine ⟨U.coeff 0 * z, ?_⟩
    rw [hU0V0, hz]
    ring
  let u := U.map modTwo
  let v := V.map modTwo
  have hu : u.coeff 0 ≠ 0 := by
    simpa [u, ZMod.intCast_zmod_eq_zero_iff_dvd] using hOddU
  have hv : v.coeff 0 ≠ 0 := by
    simpa [v, ZMod.intCast_zmod_eq_zero_iff_dvd] using hOddV
  have hnorm : X^a*V + X^b*U + C 2*(U*V) = C c*X^(2*m-1) + C 2*H := by
    apply mul_left_cancel₀ (show C (2:ℤ) ≠ 0 by simp)
    apply add_left_cancel (a := (X:Polynomial ℤ)^(2*m))
    calc
      _ = A * B := by rw [hU, hV, ← hsumdeg, pow_add]; ring
      _ = F := hprod
      _ = _ := by
        rw [hshape, C_mul, show C (4:ℤ) = C 2 * C 2 by rw [← C_mul]; norm_num]
        ring
  have hred : X^a*v + X^b*u = C (modTwo c)*X^(2*m-1) := by
    have h := congrArg (map modTwo) hnorm
    simpa only [u, v, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, h2, C_0, zero_mul, add_zero] using h
  have hab_eq : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := congrArg (fun P : Polynomial (ZMod 2) => P.coeff a) hred
      have he : a ≠ 2*m-1 := by omega
      have hlt : ¬ b ≤ a := by omega
      exact hv (by simpa [coeff_add, coeff_X_pow_mul', coeff_X_pow, he, hlt] using hh)
    · have hh := congrArg (fun P : Polynomial (ZMod 2) => P.coeff b) hred
      have he : b ≠ 2*m-1 := by omega
      have hlt : ¬ a ≤ b := by omega
      exact hu (by simpa [coeff_add, coeff_X_pow_mul', coeff_X_pow, he, hlt] using hh)
  have ham : a = m := by omega
  have hbm : b = m := by omega
  rw [ham] at hU
  rw [hbm] at hV
  rw [ham, hbm, ← mul_add, add_comm V U] at hnorm
  exact ⟨U, V, ham, hbm, hU, hV, hOddU, hOddV, hnorm⟩

/-- A mod-2 and mod-4 obstruction for the reciprocal of the second family. -/
theorem irreducible_two_adic_Q_shape {F H : Polynomial ℤ} {m : ℕ} (hm : 2 ≤ m)
    (heven : 2 ∣ m) (hmonic : F.Monic) (hdeg : F.natDegree = 2*m)
    (hshape : F = X^(2*m) + C 2 * X^(2*m-1) + C 4 * H)
    (hconst : ¬ (8:ℤ) ∣ F.coeff 0) (hmiddle : (2:ℤ) ∣ H.coeff (m-1)) :
    Irreducible F := by
  apply hmonic.irreducible_iff_natDegree.mpr
  constructor
  · intro h
    rw [h, natDegree_one] at hdeg
    omega
  · intro A B hA hB hprod
    by_contra! hab
    obtain ⟨ha, hb⟩ := hab
    obtain ⟨U, V, _, _, _, _, hOddU, _, hnorm⟩ :=
      equal_half_factors (c := 1) hm hdeg (by simpa using hshape) hconst hA hB hprod ha hb
    have h2 : modTwo 2 = 0 := by decide
    let u := U.map modTwo
    let v := V.map modTwo
    have hu : u.coeff 0 ≠ 0 := by
      simpa [u, ZMod.intCast_zmod_eq_zero_iff_dvd] using hOddU
    have hred : X^m * (u+v) = X^(2*m-1) := by
      have h := congrArg (map modTwo) hnorm
      simpa only [u, v, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        map_C, map_one, C_1, one_mul, h2, C_0, zero_mul, add_zero] using h
    have hsum : u+v = X^(m-1) := by
      rw [show 2*m-1 = m+(m-1) by omega, pow_add] at hred
      exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hred
    have huv_int : (U*V).coeff (m-1) = H.coeff (m-1) := by
      have hh := congrArg (fun P : Polynomial ℤ => P.coeff (m-1)) hnorm
      have hle : ¬ m ≤ m-1 := by omega
      have hne : m-1 ≠ 2*m-1 := by omega
      simp only [coeff_add, coeff_X_pow_mul', if_neg hle, coeff_C_mul,
        coeff_X_pow, if_neg hne, C_1, one_mul, zero_add] at hh
      omega
    have huv : (u*v).coeff (m-1) = 0 := by
      rw [show u*v = (U*V).map modTwo by simp [u, v], coeff_map, huv_int]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hmiddle
    have hsq : (u^2).coeff (m-1) = 0 := square_odd_coeff u (m-1) (by omega)
    have hfin := congrArg (fun P : Polynomial (ZMod 2) => P.coeff (m-1))
      (congrArg (fun P => u*P) hsum)
    rw [mul_add, ← pow_two, coeff_add, hsq, huv, zero_add, mul_comm u, coeff_X_pow_mul'] at hfin
    exact hu (by simpa using hfin.symm)

end A115257NoRoots

#print axioms A115257NoRoots.irreducible_two_adic_Q_shape

namespace A115257NoRoots

open Polynomial Finset
open OeisA115257 (polyQ)

private theorem integralPoly_map (q : Bool) (n : ℕ) :
    (integralPoly q n).map (Int.castRingHom ℚ) = family q n := by
  rw [family_eq]
  simp [integralPoly, Polynomial.map_sum]

private theorem integralPoly_degree (q : Bool) (n : ℕ) :
    (integralPoly q n).natDegree = n := by
  rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (by exact Int.cast_injective),
    integralPoly_map, family_degree]

private theorem integralPoly_coeff (q : Bool) (n j : ℕ) (hj : j ≤ n) :
    (integralPoly q n).coeff j = (coefficient q j : ℤ) := by
  have h := congrArg (fun P : ℚ[X] => P.coeff j) (integralPoly_map q n)
  change ((integralPoly q n).map (Int.castRingHom ℚ)).coeff j = (family q n).coeff j at h
  rw [coeff_map, family_coeff, if_pos hj] at h
  change (((integralPoly q n).coeff j : ℤ) : ℚ) = _ at h
  exact_mod_cast h

private theorem reverse_irreducible_imp_of_constant_one {f : ℤ[X]} (h0 : f.coeff 0 = 1)
    (h : Irreducible f.reverse) (hpos : 0 < f.natDegree) : Irreducible f := by
  refine ⟨fun hu => (Nat.ne_of_gt hpos) (natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b he
  have hab : a.coeff 0 * b.coeff 0 = 1 := by rw [← mul_coeff_zero, ← he, h0]
  have ha : IsUnit (a.coeff 0) := isUnit_of_mul_isUnit_left (hab ▸ isUnit_one)
  have hb : IsUnit (b.coeff 0) := isUnit_of_mul_isUnit_right (hab ▸ isUnit_one)
  have hunit (g : ℤ[X]) (hu : IsUnit (g.coeff 0)) (hr : IsUnit g.reverse) : IsUnit g := by
    have ht : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hu.ne_zero)
    have hd : g.natDegree = 0 := by
      rw [natDegree_eq_reverse_natDegree_add_natTrailingDegree, ht, natDegree_eq_zero_of_isUnit hr,
        zero_add]
    rw [eq_C_of_natDegree_eq_zero hd]
    exact hu.map C
  have hmul : f.reverse = a.reverse * b.reverse := by rw [he, reverse_mul_of_domain]
  exact (h.isUnit_or_isUnit hmul).imp (hunit a ha) (hunit b hb)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The second family is irreducible in every power-of-two degree at least eight. -/
theorem irreducible_Q_at_pow (s : ℕ) (hs : 2 ≤ s) : Irreducible (polyQ (2^(s+1))) := by
  let m := (2:ℕ)^s
  have hpow : 2^(s+1) = 2*m := by simp [m, pow_succ']
  rw [hpow]
  let f := integralPoly true (2*m)
  let F := f.reverse
  have hm : 2 ≤ m := by
    exact (show (2:ℕ)^1 ≤ 2^s by gcongr <;> omega)
  have hEven : 2 ∣ m := dvd_pow_self _ (by omega)
  have hfdeg : f.natDegree = 2*m := integralPoly_degree true _
  have hf0 : f.coeff 0 = 1 := integralPoly_constant true _
  have hcoeff (j : ℕ) (hj : j ≤ 2*m) :
      F.coeff j = (coefficient true (2*m-j) : ℤ) := by
    rw [show F = f.reverse by rfl, coeff_reverse, hfdeg, revAt_le hj]
    exact integralPoly_coeff true _ _ (by omega)
  have hFtop : F.coeff (2*m) = 1 := by
    rw [hcoeff _ le_rfl, Nat.sub_self]
    rfl
  have hFdeg : F.natDegree = 2*m := natDegree_eq_of_le_of_coeff_ne_zero
    (by simpa [F, hfdeg] using f.reverse_natDegree_le) (by simp [hFtop])
  have hFmonic : F.Monic := by rw [Monic, leadingCoeff, hFdeg, hFtop]
  have hmid : 2*m-1 < 2*m := by omega
  have hdiv : C (4:ℤ) ∣ F - X^(2*m) - C 2 * X^(2*m-1) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    simp only [coeff_sub, coeff_C_mul, coeff_X_pow]
    by_cases hi : 2*m < i
    · have hc := coeff_eq_zero_of_natDegree_lt (p := F) (hFdeg ▸ hi)
      simp [hc, show i ≠ 2*m by omega, show i ≠ 2*m-1 by omega]
    · have hle : i ≤ 2*m := by omega
      rw [hcoeff i hle]
      by_cases he : i = 2*m
      · subst i
        simp [Nat.ne_of_gt hmid, coefficient]
      · by_cases hj : i = 2*m-1
        · subst i
          rw [show 2*m-(2*m-1)=1 by omega]
          norm_num [Ne.symm (Nat.ne_of_gt hmid), coefficient]; decide
        · simp only [if_neg he, if_neg hj, mul_zero, sub_zero]
          exact_mod_cast Q_divisible_four (2*m-i) (by omega)
  obtain ⟨H, hH⟩ := hdiv
  have hshape : F = X^(2*m) + C 2*X^(2*m-1) + C 4*H := by linear_combination hH
  have hconst : ¬ (8:ℤ) ∣ F.coeff 0 := by
    rw [hcoeff 0 (by omega), Nat.sub_zero]
    intro hh
    have hh' : 2^3 ∣ coefficient true (2*m) := by exact_mod_cast hh
    have ht := (padicValNat_dvd_iff_le (coefficient_pos true (2*m)).ne').mp hh'
    rw [← hpow, Q_valuation_at_pow (s+1) (by omega)] at ht
    omega
  have hmiddle : (2:ℤ) ∣ H.coeff (m-1) := by
    have hq : 2^3 ∣ coefficient true (m+1) := by
      rw [padicValNat_dvd_iff_le (coefficient_pos true (m+1)).ne']
      exact (Q_valuation_at_pow_add_one s hs).ge
    have hdvd : (8:ℤ) ∣ F.coeff (m-1) := by
      rw [hcoeff (m-1) (by omega), show 2*m-(m-1)=m+1 by omega]
      exact_mod_cast hq
    have he := congrArg (fun p : ℤ[X] => p.coeff (m-1)) hshape
    have h1 : m-1 ≠ 2*m := by omega
    have h2 : m-1 ≠ 2*m-1 := by omega
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, if_neg h1, if_neg h2,
      mul_zero, add_zero, zero_add] at he
    obtain ⟨z, hz⟩ := hdvd
    exact ⟨z, by omega⟩
  have hF : Irreducible F :=
    irreducible_two_adic_Q_shape hm hEven hFmonic hFdeg hshape hconst hmiddle
  have hi : Irreducible f := reverse_irreducible_imp_of_constant_one hf0 hF (by rw [hfdeg]; omega)
  have hp : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    apply isUnit_iff_dvd_one.mpr
    simpa [hf0] using (C_dvd_iff_dvd_coeff _ _).mp hr 0
  have hz : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hi
  change Irreducible ((integralPoly true (2*m)).map (Int.castRingHom ℚ)) at hz
  simpa [integralPoly_map, family] using hz

end A115257NoRoots

#print axioms A115257NoRoots.irreducible_Q_at_pow

namespace A115257NoRoots

open Polynomial

private theorem two_dvd_of_map_zero {p : ℤ[X]} (h : p.map modTwo = 0) : C (2:ℤ) ∣ p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change modTwo (p.coeff i) = 0
  rw [← coeff_map, h, coeff_zero]

private theorem C_four : C (4:ℤ) = C 2 * C 2 := by rw [← C_mul]; norm_num

private theorem sub_low_of_monic_factor {f u : ℤ[X]} {m : ℕ} (hf : f.Monic)
    (hdeg : f.natDegree = m) (he : f = X^m + C 2*u) (i : ℕ) (hi : m ≤ i) :
    u.coeff i = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff i) he
  change f.coeff i = _ at h
  simp only [coeff_add, coeff_X_pow, coeff_C_mul] at h
  rcases eq_or_lt_of_le hi with heq | hlt
  · subst i
    have hf1 : f.coeff m = 1 := by rw [← hdeg, hf.coeff_natDegree]
    rw [hf1, if_pos rfl] at h
    omega
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hlt), if_neg (Nat.ne_of_gt hlt)] at h
    omega

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The first family uses the mod-4 condition on the low coefficients
and an odd coefficient in the final reduction modulo 2. -/
theorem irreducible_two_adic_P_shape {F W : ℤ[X]} {m : ℕ} (hm : 2 ≤ m)
    (heven : 2 ∣ m) (hmonic : F.Monic) (hdeg : F.natDegree = 2*m)
    (hshape : F = X^(2*m) + C 4*W)
    (hconst : ¬ (8:ℤ) ∣ F.coeff 0)
    (hw0 : W.coeff 0 % 4 = 1)
    (hwlow : ∀ i, 0 < i → i < m → (4:ℤ) ∣ W.coeff i)
    (hwtop : ¬ (2:ℤ) ∣ W.coeff (2*m-1)) : Irreducible F := by
  apply hmonic.irreducible_iff_natDegree.mpr
  constructor
  · intro h
    rw [h, natDegree_one] at hdeg
    omega
  · intro A B hA hB hprod
    by_contra! hab
    obtain ⟨ha, hb⟩ := hab
    obtain ⟨U,V,hda,hdb,hU,hV,hOddU,_,hnorm⟩ :=
      equal_half_factors (c := 0) hm hdeg (by simpa using hshape) hconst hA hB hprod ha hb
    simp only [C_0, zero_mul, zero_add] at hnorm
    let u := U.map modTwo
    let v := V.map modTwo
    let w := W.map modTwo
    have h2 : modTwo 2 = 0 := by decide
    have hu0 : u.coeff 0 ≠ 0 := by
      simpa [u, ZMod.intCast_zmod_eq_zero_iff_dvd] using hOddU
    have huv_zero : u+v = 0 := by
      have hh := congrArg (map modTwo) hnorm
      have hh' : X^m*(u+v) = 0 := by
        simpa only [u, v, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          map_X, map_C, h2, C_0, zero_mul, add_zero] using hh
      exact (mul_eq_zero.mp hh').resolve_left (pow_ne_zero _ X_ne_zero)
    have hvu : v = u := by
      have hneg := eq_neg_of_add_eq_zero_right huv_zero
      have hsum : u+u = 0 := by
        rw [← two_mul, show (2 : (ZMod 2)[X]) = 0 by exact CharP.cast_eq_zero _ 2, zero_mul]
      exact hneg.trans (eq_neg_of_add_eq_zero_right hsum).symm
    obtain ⟨T, hT⟩ := two_dvd_of_map_zero (show (U+V).map modTwo = 0 by simpa only
      [Polynomial.map_add, u, v] using huv_zero)
    have hW : W = X^m*T+U*V := by
      apply mul_left_cancel₀ (show C (2:ℤ) ≠ 0 by simp)
      rw [hT] at hnorm
      linear_combination -hnorm
    let t := T.map modTwo
    have hw : w = X^m*t+u^2 := by
      have hh := congrArg (map modTwo) hW
      simpa only [w, t, u, ← hvu, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, map_X, pow_two] using hh
    have hSmallEven (i : ℕ) (hi0 : 0 < i) (hi : i < m/2) : u.coeff i = 0 := by
      have hdiv := dvd_trans (show (2:ℤ) ∣ 4 by decide) (hwlow (2*i) (by omega) (by omega))
      have hzero : w.coeff (2*i) = 0 := by
        rw [show w = W.map modTwo by rfl, coeff_map]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      rw [hw, coeff_add, coeff_X_pow_mul', if_neg (show ¬ m ≤ 2*i by omega),
        zero_add, ← map_frobenius_expand 2 u, coeff_map, coeff_expand_mul' (by decide)] at hzero
      change (u.coeff i)^2 = 0 at hzero
      by_contra h
      exact (pow_ne_zero 2 h) hzero
    let Y := U - C (U.coeff 0)
    have hYdiv : (X:(ZMod 2)[X])^(m/2) ∣ Y.map modTwo := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      rw [show Y = U-C (U.coeff 0) by rfl, Polynomial.map_sub, map_C, coeff_sub, coeff_C]
      by_cases h0 : i = 0
      · subst i
        simp [coeff_map]
      · rw [if_neg h0, sub_zero]
        exact hSmallEven i (by omega) hi
    let M := Y /ₘ X^(m/2)
    have hYmod : (Y %ₘ X^(m/2)).map modTwo = 0 := by
      rw [map_modByMonic _ (monic_X_pow _), Polynomial.map_pow, map_X]
      exact (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mpr hYdiv
    obtain ⟨L, hL⟩ := two_dvd_of_map_zero hYmod
    have hY : Y = C 2*L + X^(m/2)*M := by
      rw [← hL]
      exact (modByMonic_add_div _ _).symm
    have hYsq : Y^2 = C 4*(L^2 + X^(m/2)*(L*M)) + X^m*M^2 := by
      rw [hY, C_four, show X^m = (X:ℤ[X])^(m/2)*(X:ℤ[X])^(m/2) by rw [← pow_add]; congr 1; omega]
      norm_num
      ring
    have hYsqd (i : ℕ) (hi : i < m) : (4:ℤ) ∣ (Y^2).coeff i := by
      rw [hYsq, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_neg (Nat.not_le_of_gt hi), add_zero]
      exact dvd_mul_right _ _
    have hWsub (i : ℕ) (hi : i < m) : (4:ℤ) ∣ (W-C (U.coeff 0)^2).coeff i := by
      rw [coeff_sub]
      by_cases hz : i = 0
      · subst i
        rw [show C (U.coeff 0)^2 = C (U.coeff 0)^2 by rfl, ← C_pow, coeff_C_zero]
        have hu : U.coeff 0 % 4 = 1 ∨ U.coeff 0 % 4 = 3 := by omega
        have hs : U.coeff 0 ^ 2 % 4 = 1 := by
          rw [pow_two, Int.mul_emod]
          rcases hu with h | h <;> rw [h] <;> decide
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hw0, hs]
        decide
      · rw [← C_pow, coeff_C, if_neg hz, sub_zero]
        exact hwlow i (by omega) hi
    have hV' : V = C 2*T-U := by linear_combination hT
    have heq : C 2*(U*(T-C (U.coeff 0))) = W-C (U.coeff 0)^2-X^m*T+Y^2 := by
      rw [hW, hV', show Y = U-C (U.coeff 0) by rfl, show C (2:ℤ) = 2 by simp]
      ring
    let c := modTwo (U.coeff 0)
    have hdivprod : (X:(ZMod 2)[X])^m ∣ u*(t-C c) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      have hc := congrArg (fun p : ℤ[X] => p.coeff i) heq
      simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_pow_mul',
        if_neg (show ¬ m ≤ i by omega), sub_zero] at hc
      obtain ⟨k,hk⟩ := hWsub i hi
      simp only [coeff_sub] at hk
      obtain ⟨j,hj⟩ := hYsqd i hi
      have hh : (2:ℤ) ∣ (U*(T-C (U.coeff 0))).coeff i := ⟨k+j, by omega⟩
      rw [show u*(t-C c) = (U*(T-C (U.coeff 0))).map modTwo by
          simp only [u, t, c, Polynomial.map_mul, Polynomial.map_sub, map_C],
        coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    have hnot : ¬ (X:(ZMod 2)[X]) ∣ u := by
      intro hp
      exact hu0 (X_dvd_iff.mp hp)
    have htdiv : (X:(ZMod 2)[X])^m ∣ t-C c :=
      prime_X.pow_dvd_of_dvd_mul_left m hnot hdivprod
    have ht_eq : t = C c := by
      ext i
      by_cases hi : i < m
      · have hz := (X_pow_dvd_iff.mp htdiv) i hi
        exact sub_eq_zero.mp (by simpa only [coeff_sub] using hz)
      · have hi' : m ≤ i := by omega
        have hh := congrArg (fun p : ℤ[X] => p.coeff i) hT
        simp only [coeff_add, coeff_C_mul, sub_low_of_monic_factor hA hda hU i hi',
          sub_low_of_monic_factor hB hdb hV i hi', zero_add] at hh
        have hTi : T.coeff i = 0 := by omega
        simp [t, hTi, coeff_C, show i ≠ 0 by omega]
    have htop : w.coeff (2*m-1) = 0 := by
      rw [hw, ht_eq, coeff_add, square_odd_coeff _ _ (by omega), add_zero,
        coeff_X_pow_mul', if_pos (by omega), coeff_C, if_neg (by omega)]
    apply hwtop
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change modTwo (W.coeff (2*m-1)) = 0
    simpa only [w, coeff_map] using htop

end A115257NoRoots

#print axioms A115257NoRoots.irreducible_two_adic_P_shape

namespace A115257NoRoots

open Polynomial
open OeisA115257 (polyP)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem binaryWeight_one (k : ℕ) (h : binaryWeight k = 1) :
    ∃ j : ℕ, k = 2^j := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hk : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      subst k
      have h0 : binaryWeight 0 = 0 := rfl
      omega
    by_cases he : 2 ∣ k
    · have heq : k = 2*(k/2) := by omega
      have hw := h
      conv_lhs at hw => rw [heq,binaryWeight_double]
      obtain ⟨j,hj⟩ := ih (k/2) (by omega) hw
      exact ⟨j+1, by rw [heq,hj,pow_succ']⟩
    · have heq : k = 2*(k/2)+1 := by omega
      have hw := h
      conv_lhs at hw => rw [heq,binaryWeight_double_add_one]
      have h0 : k/2 = 0 := by
        by_contra! hv
        have hp := binaryWeight_pos (k/2) (by omega)
        omega
      exact ⟨0,by norm_num; omega⟩

private theorem binaryWeight_between (s k : ℕ) (hlo : 2^s < k) (hhi : k < 2^(s+1)) :
    2 ≤ binaryWeight k := by
  have hw := binaryWeight_pos k (by omega)
  by_contra! h
  obtain ⟨j,hj⟩ := binaryWeight_one k (by omega)
  have ht : s < j := by
    by_contra! hs
    have hp : (2:ℕ)^j ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
    omega
  have hp : (2:ℕ)^(s+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem odd_square_mod_four (z : ℤ) (hz : ¬ (2:ℤ) ∣ z) :
    z^2 % 4 = 1 := by
  have hr : z % 4 = 1 ∨ z % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases hr with h | h <;> rw [h] <;> decide

/-- The first family is irreducible in every power-of-two degree at least four. -/
theorem irreducible_P_at_pow (s : ℕ) (hs : 1 ≤ s) : Irreducible (polyP (2^(s+1))) := by
  let m := (2:ℕ)^s
  have hpow : 2^(s+1) = 2*m := by simp [m,pow_succ']
  rw [hpow]
  let f := integralPoly false (2*m)
  let F := f.reverse
  have hm : 2 ≤ m := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have hEven : 2 ∣ m := dvd_pow_self _ (by omega)
  have hfdeg : f.natDegree = 2*m := integralPoly_degree false _
  have hf0 : f.coeff 0 = 1 := integralPoly_constant false _
  have hcoeff (j : ℕ) (hj : j ≤ 2*m) :
      F.coeff j = (coefficient false (2*m-j) : ℤ) := by
    rw [show F = f.reverse by rfl, coeff_reverse, hfdeg, revAt_le hj]
    exact integralPoly_coeff false _ _ (by omega)
  have hFtop : F.coeff (2*m) = 1 := by rw [hcoeff _ le_rfl, Nat.sub_self]; rfl
  have hFdeg : F.natDegree = 2*m := natDegree_eq_of_le_of_coeff_ne_zero
    (by simpa [F,hfdeg] using f.reverse_natDegree_le) (by simp [hFtop])
  have hFmonic : F.Monic := by rw [Monic,leadingCoeff,hFdeg,hFtop]
  have hdiv : C (4:ℤ) ∣ F-X^(2*m) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    rw [coeff_sub,coeff_X_pow]
    rcases lt_trichotomy j (2*m) with hj | hj | hj
    · rw [hcoeff j hj.le, if_neg hj.ne, sub_zero]
      have h : 2^2 ∣ coefficient false (2*m-j) := by
        rw [padicValNat_dvd_iff_le (coefficient_pos false _).ne', P_valuation]
        have := binaryWeight_pos (2*m-j) (by omega)
        omega
      exact_mod_cast h
    · subst j; simp [hFtop]
    · rw [coeff_eq_zero_of_natDegree_lt (hFdeg ▸ hj), if_neg hj.ne', sub_zero]
      exact dvd_zero _
  obtain ⟨W,hW⟩ := hdiv
  have hshape : F = X^(2*m)+C 4*W := by linear_combination hW
  have hwcoeff (j : ℕ) (hj : j < 2*m) : F.coeff j = 4 * W.coeff j := by
    rw [hshape, coeff_add,coeff_X_pow,if_neg hj.ne,zero_add,coeff_C_mul]
  have hconst : ¬ (8:ℤ) ∣ F.coeff 0 := by
    rw [hcoeff 0 (by omega), Nat.sub_zero]
    intro h
    have hh : 2^3 ∣ coefficient false (2*m) := by exact_mod_cast h
    have hval := (padicValNat_dvd_iff_le (coefficient_pos false _).ne').mp hh
    rw [← hpow, P_valuation_at_pow] at hval
    omega
  have hw0 : W.coeff 0 % 4 = 1 := by
    have hb : 2 ∣ (2*m).centralBinom := Nat.two_dvd_centralBinom_of_one_le (by omega)
    obtain ⟨b,hb'⟩ := hb
    have hbodd : ¬ (2:ℤ) ∣ (b:ℤ) := by
      intro hh
      have hh' : 2 ∣ b := by exact_mod_cast hh
      obtain ⟨c,hc⟩ := hh'
      apply hconst
      refine ⟨2*(c:ℤ)^2,?_⟩
      rw [hcoeff 0 (by omega),Nat.sub_zero]
      simp only [coefficient, Bool.false_eq_true, if_false, hb', hc,Nat.cast_pow,Nat.cast_mul]
      ring
    have h : F.coeff 0 = 4 * (b:ℤ)^2 := by
      rw [hcoeff 0 (by omega), Nat.sub_zero]
      simp only [coefficient,Bool.false_eq_true,if_false,hb',Nat.cast_pow,Nat.cast_mul]
      ring
    have he : W.coeff 0 = (b:ℤ)^2 := by
      rw [hwcoeff 0 (by omega)] at h
      omega
    rw [he]
    exact odd_square_mod_four _ hbodd
  have hwlow (i : ℕ) (hi0 : 0 < i) (hi : i < m) : (4:ℤ) ∣ W.coeff i := by
    have hb := binaryWeight_between s (2*m-i) (by change m < 2*m-i; omega) (by rw [hpow]; omega)
    have hdvd : 2^4 ∣ coefficient false (2*m-i) := by
      rw [padicValNat_dvd_iff_le (coefficient_pos false _).ne', P_valuation]
      omega
    have h : (16:ℤ) ∣ F.coeff i := by rw [hcoeff i (by omega)]; exact_mod_cast hdvd
    obtain ⟨k,hk⟩ := h
    rw [hwcoeff i (by omega)] at hk
    exact ⟨k,by omega⟩
  have hwtop : ¬ (2:ℤ) ∣ W.coeff (2*m-1) := by
    have h := hcoeff (2*m-1) (by omega)
    rw [show 2*m-(2*m-1) = 1 by omega, hwcoeff (2*m-1) (by omega)] at h
    change 4 * W.coeff (2*m-1) = 4 at h
    omega
  have hF := irreducible_two_adic_P_shape hm hEven hFmonic hFdeg hshape hconst hw0 hwlow hwtop
  have hi := reverse_irreducible_imp_of_constant_one hf0 hF (show 0 < f.natDegree by rw [hfdeg]; omega)
  have hp : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    apply isUnit_iff_dvd_one.mpr
    simpa [hf0] using (C_dvd_iff_dvd_coeff _ _).mp hr 0
  have hz : Irreducible (f.map (algebraMap ℤ ℚ)) := hp.irreducible_iff_irreducible_map_fraction_map.mp hi
  change Irreducible ((integralPoly false (2*m)).map (Int.castRingHom ℚ)) at hz
  simpa [integralPoly_map,family] using hz

end A115257NoRoots

#print axioms A115257NoRoots.irreducible_P_at_pow

namespace A115257NoRoots

open Polynomial Finset
open OeisA115257 (polyP polyQ)

private noncomputable def quartic {R : Type*} [CommSemiring R] (a b c d : R) : Polynomial R :=
  X^4 + C a * X^3 + C b * X^2 + C c * X + C d

private theorem quartic_degree {R : Type*} [CommSemiring R] [Nontrivial R] (a b c d : R) :
    (quartic a b c d).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp [show j ≠ 0 by omega, show 1 ≠ j by omega, show j ≠ 2 by omega,
      show j ≠ 3 by omega, show j ≠ 4 by omega]
  · simp [quartic, coeff_X_pow]

private theorem quartic_monic {R : Type*} [CommSemiring R] [Nontrivial R] (a b c d : R) :
    (quartic a b c d).Monic := by
  rw [Monic, leadingCoeff, quartic_degree]
  simp [quartic, coeff_X_pow]

private theorem quad_shape {K : Type*} [Field K] {f : Polynomial K}
    (hf : f.Monic) (hd : f.natDegree = 2) :
    f = X^2 + C (f.coeff 1)*X + C (f.coeff 0) := by
  have htop : f.coeff 2 = 1 := by rw [← hd, hf.coeff_natDegree]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
  norm_num [sum_range_succ, htop]
  ring

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem quartic_irreducible_mod_thirteen (a b c d : ZMod 13)
    (hroot : ∀ x, x^4+a*x^3+b*x^2+c*x+d ≠ 0)
    (hquad : ∀ x y, let z := a-x; let w := b-y-x*z;
      x*w+y*z ≠ c ∨ y*w ≠ d) :
    Irreducible (quartic a b c d) := by
  apply (quartic_monic a b c d).irreducible_iff_natDegree'.mpr
  constructor
  · intro h
    have := congrArg natDegree h
    simp [quartic_degree] at this
  · intro f g hf hg hprod hsmall
    rw [quartic_degree, mem_Ioc] at hsmall
    have hgd : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    rcases hgd with h1 | h2
    · have hd : g.degree = 1 := by
        rw [← Nat.cast_one, degree_eq_iff_natDegree_eq_of_pos (by simp), h1]
      obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hd
      change g.eval x = 0 at hx
      have hz : (quartic a b c d).eval x = 0 := by rw [← hprod, eval_mul, hx, mul_zero]
      exact hroot x (by simpa [quartic] using hz)
    · have hfd : f.natDegree = 2 := by
        have hd := hf.natDegree_mul hg
        rw [hprod, quartic_degree, h2] at hd
        omega
      let x := f.coeff 1
      let y := f.coeff 0
      let z := g.coeff 1
      let w := g.coeff 0
      have hexp : quartic (x+z) (y+w+x*z) (x*w+y*z) (y*w) = quartic a b c d := by
        calc
          _ = f*g := by rw [quad_shape hf hfd, quad_shape hg h2]; simp [quartic, C_add, C_mul, x, y, z, w]; ring
          _ = _ := hprod
      have hA : x+z = a := by
        have h := congrArg (fun f : (ZMod 13)[X] => f.coeff 3) hexp
        simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
        norm_num at h
        exact h
      have hB : y+w+x*z = b := by
        have h := congrArg (fun f : (ZMod 13)[X] => f.coeff 2) hexp
        simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
        norm_num at h
        exact h
      have hC : x*w+y*z = c := by
        have h := congrArg (fun f : (ZMod 13)[X] => f.coeff 1) hexp
        simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
        norm_num at h
        exact h
      have hD : y*w = d := by
        have h := congrArg (fun f : (ZMod 13)[X] => f.coeff 0) hexp
        simp only [quartic, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
        norm_num at h
        exact h
      have hz : a-x = z := by linear_combination -hA
      have hw : b-y-x*z = w := by linear_combination -hB
      have h := hquad x y
      change x*(b-y-x*(a-x))+y*(a-x) ≠ c ∨ y*(b-y-x*(a-x)) ≠ d at h
      rw [hz, hw] at h
      exact h.elim (fun h => h hC) (fun h => h hD)

private theorem quartic_P_certificate :
    Irreducible (quartic (4 : ZMod 13) 10 10 12) :=
  quartic_irreducible_mod_thirteen _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem quartic_Q_certificate :
    Irreducible (quartic (2 : ZMod 13) 12 9 5) :=
  quartic_irreducible_mod_thirteen _ _ _ _ (by decide +kernel) (by decide +kernel)

private theorem reciprocal_quartic (q : Bool) :
    (integralPoly q 4).reverse =
      if q then quartic 2 12 100 980 else quartic 4 36 400 4900 := by
  ext j
  by_cases hj : j ≤ 4
  · rw [coeff_reverse, integralPoly_degree, revAt_le hj, integralPoly_coeff q 4 _ (by omega)]
    interval_cases j <;> cases q <;>
      norm_num [quartic, coeff_X_pow, coeff_X, coefficient, Nat.centralBinom, Nat.choose]
  · have hd : (integralPoly q 4).reverse.natDegree ≤ 4 := by
      simpa [integralPoly_degree] using (integralPoly q 4).reverse_natDegree_le
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_of_not_ge hj))]
    cases q <;>
      simp only [Bool.false_eq_true, if_false, if_true, quartic, coeff_add, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C] <;>
      simp [show j ≠ 0 by omega, show 1 ≠ j by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega]

private theorem quartic_map (a b c d : ℤ) :
    (quartic a b c d).map (Int.castRingHom (ZMod 13)) =
      quartic (a : ZMod 13) (b : ZMod 13) (c : ZMod 13) (d : ZMod 13) := by
  simp [quartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

set_option maxHeartbeats 1000000 in
/-- Both degree-four exact polynomials are irreducible by reduction modulo 13. -/
theorem irreducible_degree_four : Irreducible (polyP 4) ∧ Irreducible (polyQ 4) := by
  have h (q : Bool) : Irreducible (family q 4) := by
    let f := integralPoly q 4
    let F := f.reverse
    have h0 : f.coeff 0 = 1 := integralPoly_constant _ _
    have hmonic : F.Monic := by
      change (integralPoly q 4).reverse.Monic
      rw [reciprocal_quartic]
      cases q
      · exact quartic_monic (R := ℤ) 4 36 400 4900
      · exact quartic_monic (R := ℤ) 2 12 100 980
    have hmod : Irreducible (F.map (Int.castRingHom (ZMod 13))) := by
      change Irreducible ((integralPoly q 4).reverse.map _)
      rw [reciprocal_quartic]
      cases q
      · simp only [Bool.false_eq_true, if_false, quartic_map]
        convert quartic_P_certificate using 2 <;> decide
      · simp only [if_true, quartic_map]
        convert quartic_Q_certificate using 2 <;> decide
    have hF := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13)) F hmonic hmod
    have hi := reverse_irreducible_imp_of_constant_one h0 hF
      (show 0 < f.natDegree by simp [f, integralPoly_degree])
    have hp : f.IsPrimitive := by
      apply isPrimitive_iff_isUnit_of_C_dvd.mpr
      intro r hr
      apply isUnit_iff_dvd_one.mpr
      simpa [h0] using (C_dvd_iff_dvd_coeff _ _).mp hr 0
    have hz : Irreducible (f.map (algebraMap ℤ ℚ)) :=
      hp.irreducible_iff_irreducible_map_fraction_map.mp hi
    change Irreducible ((integralPoly q 4).map (Int.castRingHom ℚ)) at hz
    simpa [integralPoly_map] using hz
  exact ⟨h false, h true⟩

/-- Both conjectured irreducibilities hold for every power-of-two degree. -/
theorem irreducible_at_power_of_two (s : ℕ) :
    Irreducible (polyP (2^s)) ∧ Irreducible (polyQ (2^s)) := by
  by_cases hs : 3 ≤ s
  · let r := s-1
    have hr : 2 ≤ r := by dsimp [r]; omega
    have he : s = r+1 := by dsimp [r]; omega
    rw [he]
    exact ⟨irreducible_P_at_pow r (by omega), irreducible_Q_at_pow r hr⟩
  · interval_cases s
    · exact irreducible_through_three 1 (by decide) (by decide)
    · exact irreducible_through_three 2 (by decide) (by decide)
    · exact irreducible_degree_four

end A115257NoRoots

#print axioms A115257NoRoots.irreducible_degree_four

#print axioms A115257NoRoots.irreducible_at_power_of_two
