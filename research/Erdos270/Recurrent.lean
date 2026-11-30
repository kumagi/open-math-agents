import Linear270
import PlateauBase

/-! Near-linear records and irrationality in the monotone Erdős 270 problem. -/

namespace Erdos270Records

open Finset Filter Plateau270

private def denominator (s m : ℕ) : ℕ := ∏ i ∈ Icc (m+1) (2*m+s), i

private lemma denominator_zero (m : ℕ) : denominator 0 m = dd m := by
  simp [denominator, dd, two_mul]

private lemma denominator_one (m : ℕ) : denominator 1 m = (2*m+1)*dd m := by
  unfold denominator
  rw [prod_Icc_succ_top (by omega), ← denominator_zero m]
  simp [denominator, mul_comm]

private lemma denominator_succ {s : ℕ} (hs : s ≤ 1) (m : ℕ) :
    denominator s (m+1) = denominator s m * (4*m+2+4*s) := by
  interval_cases s
  · simp [denominator_zero,dd_succ]
  · simp only [denominator_one,dd_succ]
    ring

private lemma denominator_dvd {s i m : ℕ} (hs : s ≤ 1) (hi : i ≤ m) :
    denominator s i ∣ denominator s m := by
  induction m, hi using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [denominator_succ hs]; exact ih.trans (dvd_mul_right _ _)

private lemma denominator_pos (s m : ℕ) : 0 < denominator s m :=
  prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega

private lemma fixed_dvd_denominator {s m q : ℕ} (hq : 0 < q) (hm : q ≤ m) :
    q ∣ denominator s m := by
  let k := m - m%q + q
  have hdiv : q ∣ k := ⟨m/q+1, by
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [k]
    have h := Nat.mod_add_div m q
    omega⟩
  have hk : k ∈ Icc (m+1) (2*m+s) := by
    have hmod := Nat.mod_lt m hq
    apply mem_Icc.mpr
    dsimp [k]
    omega
  exact hdiv.trans (dvd_prod_of_mem (fun i : ℕ => i) hk)

theorem fixed_dvd_dd {m q : ℕ} (hq : 0 < q) (hm : q ≤ m) : q ∣ dd m := by
  rw [← denominator_zero m]
  exact fixed_dvd_denominator hq hm

theorem P_eq_prod (n k : ℕ) : P n k = ∏ i ∈ Icc (n+2) (n+1+k), i := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [psucc, ih, ← Nat.add_assoc, prod_Icc_succ_top (by omega)]
    rw [mul_comm]
    congr 1
    omega

private lemma term_dvd {a s m i : ℕ} {f : ℕ → ℕ}
    (hs : s ≤ 1) (ha : a ≤ i+1) (hi : i < m+a) (hf : f (i+1)+2*a ≤ i+1+s) :
    P i (f (i+1)) ∣ denominator s m := by
  rw [P_eq_prod]
  apply dvd_trans _ (denominator_dvd hs (show i+1-a ≤ m by omega))
  unfold denominator
  apply prod_dvd_prod_of_subset
  intro j hj
  simp only [mem_Icc] at hj ⊢
  omega

private lemma denominator_lt_tail {s a m : ℕ} (ha : a ≤ 1) (hm : 6 ≤ m) :
    denominator s m < (m+s-a) * P (m+a) (m+s-a) := by
  let B := ∏ i ∈ Icc (m+1) (m+a+1), i
  have hB : B ≤ (m+1)*(m+2) := by
    dsimp [B]
    interval_cases a
    · simpa only [Nat.add_zero, Icc_self, prod_singleton] using
        Nat.le_mul_of_pos_right (m+1) (by omega : 0 < m+2)
    · rw [prod_Icc_succ_top (by omega), Icc_self, prod_singleton]
  have hcut : B * P (m+a) (m+s-a) = denominator s m * (2*m+s+1) := by
    rw [P_eq_prod, denominator, ← prod_Icc_succ_top (by omega)]
    dsimp [B]
    simp only [← Ico_add_one_right_eq_Icc]
    rw [show m+a+1+1=m+a+2 by omega,
      prod_Ico_consecutive (fun j : ℕ => j) (by omega) (by omega)]
    rw [show m+a+1+(m+s-a)+1=2*m+s+1+1 by omega]
  have hineq : (m+1)*(m+2) < (m+s-a)*(2*m+s+1) := by
    have h₁ : m-1 ≤ m+s-a := by omega
    have h₂ : 2*m+1 ≤ 2*m+s+1 := by omega
    apply lt_of_lt_of_le _ (Nat.mul_le_mul h₁ h₂)
    have hpos : (6:ℝ) ≤ m := by exact_mod_cast hm
    have hcalc : (((m+1)*(m+2) : ℕ) : ℝ) < (((m-1)*(2*m+1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ m-6 by linarith)
        (show (0:ℝ) ≤ (m:ℝ)+2 by positivity)]
    exact_mod_cast hcalc
  apply Nat.lt_of_mul_lt_mul_right (a := 2*m+s+1)
  calc
    denominator s m * (2*m+s+1) = B * P (m+a) (m+s-a) := hcut.symm
    _ < ((m+s-a)*(2*m+s+1))*P (m+a) (m+s-a) :=
      Nat.mul_lt_mul_of_pos_right (hB.trans_lt hineq) (ppos _ _)
    _ = ((m+s-a)*P (m+a) (m+s-a))*(2*m+s+1) := by ring

/-- Repeatedly reaching the eventual near-linear upper bound forces irrationality.
The parameters give deficits zero, one, and two. -/
theorem irrational_of_recurrent_bound (f : ℕ → ℕ) (hf : Monotone f) (ht : Tendsto f atTop atTop)
    {a s : ℕ} (ha : a ≤ 1) (hs : s ≤ 1)
    (hupper : ∀ᶠ n in atTop, f n + 2*a ≤ n+s)
    (hreach : ∃ᶠ n in atTop, f n + 2*a = n+s) : Irrational (Erdos270.series f) := by
  rintro ⟨q,hq⟩
  let t := fun n => term n (f (n+1))
  have hqt : (q : ℝ) = ∑' i, t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [P_eq_prod, Nat.cast_prod])
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hupper.and (tendsto_atTop.mp ht 2))
  have htpos (i : ℕ) : 0 < t i := inv_pos.mpr (by exact_mod_cast ppos i (f (i+1)))
  have hsum : Summable t := by
    apply (summable_nat_add_iff K).mp
    have hbase := (constant_tail K 0).summable
    apply hbase.of_nonneg_of_le (fun i => (htpos _).le)
    intro i
    exact (anti (i+K)).antitone (hK _ (by omega)).2
  let A := q.den * ∏ i ∈ range K, P i (f (i+1))
  have hA : 0 < A := Nat.mul_pos q.den_pos (prod_pos fun i _ => ppos i (f (i+1)))
  obtain ⟨n,hn,he⟩ := frequently_atTop.mp hreach (K+A+a+7)
  let m := n-a-1
  let M := m+a
  have hm : 6 ≤ m := by dsimp [m]; omega
  have hM : M+1=n := by dsimp [M,m]; omega
  have hAden : A ∣ denominator s m := fixed_dvd_denominator hA (by dsimp [m]; omega)
  let D := denominator s m
  have hD : (0:ℝ) < D := by exact_mod_cast denominator_pos s m
  have hdiv (i : ℕ) (hi : i < M) : P i (f (i+1)) ∣ D := by
    by_cases hx : i < K
    · exact ((dvd_prod_of_mem (fun j => P j (f (j+1))) (mem_range.mpr hx)).trans
        (dvd_mul_left _ _)).trans hAden
    · exact term_dvd hs (by omega) hi (hK _ (by omega)).1
  obtain ⟨u,hu⟩ : q.den ∣ D := (dvd_mul_right _ _).trans hAden
  obtain ⟨z,hz⟩ : ∑ i ∈ range M, (D : ℝ)*t i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(D / P i (f (i+1)) : ℕ), by
      rw [eq_intCast, Int.cast_natCast, Nat.cast_div (hdiv i (mem_range.mp hi))
        (by exact_mod_cast (ppos i (f (i+1))).ne')]
      rfl⟩
  rw [eq_intCast] at hz
  have hpoint : f (M+1) = (m+s-a-1)+2 := by rw [hM]; dsimp [M] at hM; omega
  let k := m+s-a-1
  have hcomp : ∀ i, t (i+M) ≤ term (i+M) (k+2) := by
    intro i
    apply (anti (i+M)).antitone
    exact hpoint ▸ hf (show M+1 ≤ i+M+1 by omega)
  have htailpos : 0 < ∑' i, t (i+M) :=
    ((summable_nat_add_iff M).mpr hsum).tsum_pos (fun i => (htpos _).le) 0 (htpos _)
  have htail : (∑' i, t (i+M)) ≤ tail M k := by
    rw [← (constant_tail M k).tsum_eq]
    exact ((summable_nat_add_iff M).mpr hsum).tsum_le_tsum hcomp (constant_tail M k).summable
  have hsmall : (D:ℝ)*tail M k < 1 := by
    unfold tail
    rw [← div_eq_mul_inv]
    apply (div_lt_one (by exact_mod_cast dpos M k)).mpr
    have hk : k+1=m+s-a := by dsimp [k]; omega
    rw [den,hk]
    exact_mod_cast denominator_lt_tail ha hm
  have heq := (hsum.mul_left (D:ℝ)).sum_add_tsum_nat_add M
  simp only [tsum_mul_left] at heq
  rw [← hqt,← hz] at heq
  have hrat := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
  have hDe : (D:ℝ) = q.den*u := by exact_mod_cast hu
  push_cast at hrat
  have key : (D:ℝ)*(∑' i, t (i+M)) = ((u*q.num-z : ℤ) : ℝ) := by
    push_cast
    linear_combination heq + (q:ℝ)*hDe + (u:ℝ)*hrat
  have hlo := mul_pos hD htailpos
  have hhi := (mul_le_mul_of_nonneg_left htail hD.le).trans_lt hsmall
  rw [key] at hlo hhi
  have hi0 := Int.cast_pos.mp hlo
  have hi1 : u*q.num-z < 1 := by exact_mod_cast hhi
  omega

private lemma stricter_after_last_return {f : ℕ → ℕ} {c : ℕ}
    (hu : ∀ᶠ n in atTop, f n+c ≤ n) (he : ¬ ∃ᶠ n in atTop, f n+c = n) :
    ∀ᶠ n in atTop, f n+(c+1) ≤ n := by
  filter_upwards [hu, not_frequently.mp he] with n hn hne
  omega

/-- Rationality forces the order eventually to stay at least three below the index. -/
theorem eventual_gap_of_rational (f : ℕ → ℕ) (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, f n+3 ≤ n := by
  have he₀ : ¬ ∃ᶠ n in atTop, f n = n := by
    intro he
    exact hr (irrational_of_recurrent_bound f hf ht (a := 0) (s := 0) (by decide) (by decide)
      (by simpa using hu) (by simpa using he))
  have hu₁ : ∀ᶠ n in atTop, f n+1 ≤ n := by
    simpa using stricter_after_last_return (c := 0) (by simpa using hu) (by simpa using he₀)
  have he₁ : ¬ ∃ᶠ n in atTop, f n+1 = n := by
    intro he
    apply hr (irrational_of_recurrent_bound f hf ht (a := 1) (s := 1) (by decide) (by decide) ?_ ?_)
    · filter_upwards [hu₁] with n hn
      omega
    · exact he.mono (fun n hn => by omega)
  have hu₂ := stricter_after_last_return hu₁ he₁
  have he₂ : ¬ ∃ᶠ n in atTop, f n+2 = n := by
    intro he
    exact hr (irrational_of_recurrent_bound f hf ht (a := 1) (s := 0) (by decide) (by decide)
      (by simpa using hu₂) (by simpa using he))
  simpa using stricter_after_last_return hu₂ he₂

/-- The monotone sum is irrational whenever the order comes within two of the index
infinitely often and is eventually at most the index. -/
theorem irrational_of_frequent_near_index (f : ℕ → ℕ) (hf : Monotone f) (ht : Tendsto f atTop atTop)
    (hu : ∀ᶠ n in atTop, f n ≤ n) (hclose : ∃ᶠ n in atTop, n ≤ f n+2) :
    Irrational (Erdos270.series f) := by
  by_contra hr
  have hgap := eventual_gap_of_rational f hf ht hu hr
  exact (not_frequently.mpr (hgap.mono fun n hn => by omega)) hclose

end Erdos270Records

#print axioms Erdos270Records.irrational_of_recurrent_bound
#print axioms Erdos270Records.eventual_gap_of_rational
#print axioms Erdos270Records.irrational_of_frequent_near_index
