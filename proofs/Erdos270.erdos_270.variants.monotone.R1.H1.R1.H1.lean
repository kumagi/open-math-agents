import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1
import Mathlib

/-! Finite positive-tail and prefix-denominator arguments for the monotone factorial series. -/

/-! Rational approximations from the first place where the monotone order exceeds a cutoff.
The summation index n here corresponds to the integer n+1 in the original series. -/
noncomputable section
namespace Plateau270
open Finset Filter
open scoped Topology

def P (n k : ℕ) := (n+2).ascFactorial k
def term (n k : ℕ) : ℝ := ((P n k : ℕ) : ℝ)⁻¹
def den (n m : ℕ) := (m+1) * P n (m+1)
def tail (n m : ℕ) : ℝ := ((den n m : ℕ) : ℝ)⁻¹

theorem ppos (n k : ℕ) : 0 < P n k := Nat.ascFactorial_pos (n+1) _
theorem dpos (n m : ℕ) : 0 < den n m := Nat.mul_pos (by omega) (ppos _ _)
theorem psucc (n k : ℕ) : P n (k+1) = (n+2+k)*P n k := Nat.ascFactorial_succ

theorem anti (n : ℕ) : StrictAnti (term n) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  apply inv_strictAnti₀ (by exact_mod_cast ppos n k)
  change (P n k : ℝ) < (P n (k+1) : ℝ)
  exact_mod_cast (show P n k < P n (k+1) by rw [psucc]; nlinarith [ppos n k])

theorem telescopes (n m : ℕ) : term n (m+2) = tail n m - tail (n+1) m := by
  let W := (den n m : ℝ) * (n+m+3)
  have hw : 0 < W := by dsimp [W]; exact mul_pos (by exact_mod_cast dpos n m) (by positivity)
  have htop : (n+2)*P (n+1) (m+1) = P n (m+2) := by
    rw [psucc n (m+1)]
    exact Nat.succ_ascFactorial (n+2) (m+1)
  have h₁ : (m+1:ℝ) * (P n (m+2) : ℝ) = W := by
    dsimp [W,den]; rw [psucc n (m+1)]; push_cast; ring
  have h₂ : (den (n+1) m : ℝ) * (n+2) = W := by
    rw [← h₁, ← htop]; unfold den; push_cast; ring
  unfold term tail
  apply (mul_left_inj' hw.ne').mp
  rw [sub_mul]
  have h₃ : (↑(P n (m+2)) : ℝ)⁻¹ * W = m+1 := by
    rw [← h₁]; field_simp [show (P n (m+2):ℝ) ≠ 0 by exact_mod_cast (ppos _ _).ne']
  have h₄ : (↑(den n m) : ℝ)⁻¹ * W = n+m+3 := by
    dsimp [W]; rw [inv_mul_cancel_left₀ (by exact_mod_cast (dpos n m).ne')]
  have h₅ : (↑(den (n+1) m) : ℝ)⁻¹ * W = n+2 := by
    rw [← h₂,inv_mul_cancel_left₀ (by exact_mod_cast (dpos (n+1) m).ne')]
  rw [h₃,h₄,h₅]; ring

theorem constant_tail (a m : ℕ) : HasSum (fun i => term (i+a) (m+2)) (tail a m) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => inv_nonneg.mpr (Nat.cast_nonneg _)) _).mpr
  have hd : Tendsto (fun i : ℕ => (den (i+a) m : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    exact_mod_cast (show i ≤ den (i+a) m by
      have h := ppos (i+a) m
      unfold den
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega : 0 < m+1))
      rw [psucc]
      apply le_trans _ (Nat.le_mul_of_pos_right _ h)
      omega)
  have hzero := tendsto_inv_atTop_zero.comp hd
  have hsum (N : ℕ) : ∑ i ∈ range N, term (i+a) (m+2) = tail a m - tail (N+a) m := by
    simp_rw [telescopes]
    simpa only [Nat.zero_add,Nat.add_right_comm] using sum_range_sub' (fun j => tail (j+a) m) N
  change Tendsto (fun N : ℕ => ∑ i ∈ range N, term (i+a) (m+2)) _ _
  simp_rw [hsum]
  change Tendsto (fun n => tail a m - tail (n+a) m) _ _
  simpa only [sub_zero] using (tendsto_const_nhds (x := tail a m)).sub (show Tendsto (fun i => tail (i+a) m) _ _ from hzero)

end Plateau270

namespace Erdos270Records
open Plateau270 Finset
theorem P_eq_prod (n k : ℕ) : P n k = ∏ i ∈ Icc (n+2) (n+1+k), i := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [psucc, ih, ← Nat.add_assoc, prod_Icc_succ_top (by omega)]
    rw [mul_comm]
    congr 1
    omega

end Erdos270Records

/-! A jump-size obstruction from the least common multiple of prefix denominators. -/
namespace Erdos270Jumps
open Finset Filter Plateau270 Chebyshev Nat

def prefixDen (n m : ℕ) := m.factorial*lcmUpto (n+m)

private lemma lcm_mono_dvd {i j : ℕ} (h : i≤j) : lcmUpto i ∣ lcmUpto j := by
  unfold lcmUpto
  apply Finset.lcm_dvd
  intro k hk
  exact dvd_lcm (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans h⟩)

theorem prefix_dvd (f : ℕ → ℕ) (hf : Monotone f) {n i : ℕ} (hi : i<n) :
    P i (f (i+1)) ∣ prefixDen n (f n) := by
  have hl := hf (show i+1≤n by omega)
  unfold P prefixDen
  rw [Nat.ascFactorial_eq_factorial_mul_choose (i+1)]
  apply Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hl)
  exact (choose_dvd_lcmUpto (by omega)).trans (lcm_mono_dvd (by omega))

/-- A rational monotone series forces the telescoping tail denominator at the
next jump to fit inside a common denominator that depends only on n and f(n). -/
theorem eventual_tail_den_bound {f : ℕ → ℕ} (hf : Monotone f)
    (ht : Tendsto f atTop atTop) (hr : ¬ Irrational (Erdos270.series f)) :
    ∀ᶠ n in atTop, (f (n+1)-1)*P n (f (n+1)-1) ≤ prefixDen n (f n) := by
  obtain ⟨q,hq⟩ := not_not.mp hr
  let t := fun i => term i (f (i+1))
  have hqt : (q:ℝ) = ∑' i,t i := hq.trans (by
    unfold Erdos270.series t term
    simp only [Erdos270Records.P_eq_prod, Nat.cast_prod])
  have hp (i : ℕ) : 0<t i := inv_pos.mpr (by exact_mod_cast ppos i (f (i+1)))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 2)
  have hs : Summable t := by
    apply (summable_nat_add_iff K).mp
    apply (constant_tail K 0).summable.of_nonneg_of_le (fun i => (hp _).le)
    intro i
    exact (anti (i+K)).antitone (hK _ (by omega))
  filter_upwards [eventually_ge_atTop (max K q.den)] with n hn
  let D := prefixDen n (f n)
  have hden : q.den ∣ D := by
    apply dvd_trans _ (dvd_mul_left _ _)
    change q.den ∣ (Icc 1 (n+f n)).lcm id
    apply dvd_lcm (b:=q.den)
    exact mem_Icc.mpr ⟨q.den_pos,by omega⟩
  have hD : 0<D := Nat.mul_pos (Nat.factorial_pos _) (lcmUpto_pos _)
  obtain ⟨u,hu⟩ := hden
  obtain ⟨z,hz⟩ : ∑ i ∈ range n, (D:ℝ)*t i ∈ (Int.castRingHom ℝ).range :=
    sum_mem fun i hi => ⟨(D/P i (f (i+1)):ℕ), by
      rw [eq_intCast,Int.cast_natCast,Nat.cast_div (prefix_dvd f hf (mem_range.mp hi))
        (by exact_mod_cast (ppos _ _).ne')]
      rfl⟩
  rw [eq_intCast] at hz
  have heq := (hs.mul_left (D:ℝ)).sum_add_tsum_nat_add n
  simp only [tsum_mul_left] at heq
  rw [← hqt,← hz] at heq
  have hqr := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
  push_cast at hqr
  have hv : (D:ℝ) = q.den*u := by exact_mod_cast hu
  have hInt : (D:ℝ)*(∑' i,t (i+n)) = ((u*q.num-z:ℤ):ℝ) := by
    push_cast
    linear_combination heq + (q:ℝ)*hv + (u:ℝ)*hqr
  have hpos := ((summable_nat_add_iff n).mpr hs).tsum_pos (fun i => (hp _).le) 0 (hp _)
  have hpz := mul_pos (by exact_mod_cast hD : 0<(D:ℝ)) hpos
  rw [hInt] at hpz
  have hone : 1 ≤ u*q.num-z := by have := Int.cast_pos.mp hpz; omega
  let k := f (n+1)-2
  have hg : f (n+1)=k+2 := by have := hK (n+1) (by omega); dsimp [k]; omega
  have htail : (∑' i,t (i+n)) ≤ tail n k := by
    rw [← (constant_tail n k).tsum_eq]
    apply ((summable_nat_add_iff n).mpr hs).tsum_le_tsum _ (constant_tail n k).summable
    intro i
    apply (anti (i+n)).antitone
    rw [← hg]
    exact hf (by omega)
  have hlow : 1 ≤ (D:ℝ)*(∑' i,t (i+n)) := by rw [hInt]; exact_mod_cast hone
  have hall := hlow.trans (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg D))
  unfold tail at hall
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast dpos n k : (0:ℝ) < den n k), one_mul] at hall
  have hdle : den n k ≤ D := by exact_mod_cast hall
  rw [hg,show k+2-1=k+1 by omega]
  exact hdle

theorem jump_product {n m r : ℕ} (ht : (r-1)*P n (r-1) ≤ prefixDen n m) :
    (n+m).choose m * (n+m+2)^(r-m-1) ≤ lcmUpto (n+m) := by
  by_cases hj : m+1 < r
  · let g := r-m-1
    have he : r-1=m+g := by dsimp [g]; omega
    have hpow := Nat.pow_succ_le_ascFactorial (n+2+m) g
    have hsplit : P n m * (n+2+m).ascFactorial g = P n (r-1) := by
      rw [he]
      exact Nat.ascFactorial_mul_ascFactorial (n+2) m g
    have hbase : m.factorial*(n+m).choose m ≤ P n m := by
      unfold P
      rw [Nat.ascFactorial_eq_factorial_mul_choose (n+1)]
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    apply (Nat.mul_le_mul_left_iff (Nat.factorial_pos m)).mp
    calc
      _ = (m.factorial*(n+m).choose m) * (n+2+m)^g := by dsimp [g]; rw [show n+2+m=n+m+2 by omega]; ring
      _ ≤ P n m * (n+2+m).ascFactorial g := Nat.mul_le_mul hbase hpow
      _ = P n (r-1) := hsplit
      _ ≤ (r-1)*P n (r-1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := ht
  · rw [show r-m-1=0 by omega,pow_zero,mul_one]
    exact Nat.le_of_dvd (lcmUpto_pos _) (choose_dvd_lcmUpto (by omega))

end Erdos270Jumps

open Filter

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1.H1 := by
  intro f hf ht hr
  filter_upwards [Erdos270Jumps.eventual_tail_den_bound hf ht hr] with n hn
  exact Erdos270Jumps.jump_product hn
