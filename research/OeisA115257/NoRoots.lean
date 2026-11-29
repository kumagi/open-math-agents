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
