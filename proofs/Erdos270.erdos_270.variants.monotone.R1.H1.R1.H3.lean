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

end Erdos270Jumps

/-! A certificate using only natural numbers excludes a specified denominator
from a monotone factorial series. -/
namespace Erdos270Modular
open Filter Finset Plateau270 Erdos270Jumps

def denominator (f : ℕ → ℕ) (n : ℕ) : ℕ := prefixDen n (f n)

def numerator (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, denominator f n / P i (f (i+1))

def nextDen (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (f (n+1)-1)*P n (f (n+1)-1)

/-- The distance in the common prefix denominator to the next integer
strictly above the scaled prefix. -/
def gap (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  denominator f n - (q*numerator f n) % denominator f n

def certificate (q : ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  2 ≤ f (n+1) ∧ q*denominator f n < gap q f n * nextDen f n

lemma denom_pos (f : ℕ → ℕ) (n : ℕ) : 0 < denominator f n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.lcmUpto_pos _)

lemma numerator_eq (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    (numerator f n:ℝ) = denominator f n * ∑ i ∈ range n, term i (f (i+1)) := by
  unfold numerator
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold denominator
  rw [Nat.cast_div (prefix_dvd f hf (mem_range.mp hi)) (by exact_mod_cast (ppos i (f (i+1))).ne')]
  rfl

lemma gap_identity (q : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    q*numerator f n+gap q f n = (q*numerator f n / denominator f n +1)*denominator f n := by
  let a := q*numerator f n
  let d := denominator f n
  have h := Nat.div_add_mod a d
  have hr : a%d < d := Nat.mod_lt a (denom_pos f n)
  change a+(d-a%d)=(a/d+1)*d
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/d) d]
  omega

lemma series_eq (f : ℕ → ℕ) :
    Erdos270.series f = ∑' i, term i (f (i+1)) := by
  unfold Erdos270.series term
  simp only [Erdos270Records.P_eq_prod,Nat.cast_prod]

lemma tail_bounds (f : ℕ → ℕ) (hf : Monotone f) {n : ℕ} (horder : 2 ≤ f (n+1)) :
    let t := fun i => term i (f (i+1))
    Summable t ∧ 0 < (∑' i,t (i+n)) ∧ (∑' i,t (i+n)) ≤ (nextDen f n:ℝ)⁻¹ := by
  let t := fun i => term i (f (i+1))
  have hp (i : ℕ) : 0<t i := inv_pos.mpr (by exact_mod_cast ppos _ _)
  let k := f (n+1)-2
  have hr : f (n+1)=k+2 := by dsimp [k]; omega
  have hmaj (i : ℕ) : t (i+n) ≤ term (i+n) (k+2) := by
    apply (anti _).antitone
    rw [← hr]
    exact hf (by omega)
  have hs := (constant_tail n k).summable.of_nonneg_of_le (fun i => (hp (i+n)).le) hmaj
  have hden : den n k = nextDen f n := by unfold den nextDen; rw [hr]; rfl
  refine ⟨(summable_nat_add_iff n).mp hs,hs.tsum_pos (fun i => (hp _).le) 0 (hp _),?_⟩
  have hb := hs.tsum_le_tsum hmaj (constant_tail n k).summable
  rw [(constant_tail n k).tsum_eq] at hb
  simpa only [tail,hden] using hb

/-- One finite witness rules out every rational with this denominator. -/
theorem excludes_integer {q n : ℕ} {f : ℕ → ℕ} (hf : Monotone f) (hq : 0<q)
    (hc : certificate q f n) (z : ℤ) : (q:ℝ)*Erdos270.series f ≠ z := by
  intro hz
  obtain ⟨ho,hcert⟩ := hc
  let D := denominator f n
  let A := q*numerator f n
  let v := A / D
  let t := fun i => term i (f (i+1))
  let T := ∑' i,t (i+n)
  have hd : 0<(D:ℝ) := by exact_mod_cast denom_pos f n
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have he : 0<(nextDen f n:ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0<f (n+1)-1) (ppos _ _)
  obtain ⟨hs,hpos,ht⟩ := tail_bounds f hf ho
  have hsum := hs.sum_add_tsum_nat_add n
  change (∑ i ∈ range n, t i) + T = _ at hsum
  rw [← series_eq f] at hsum
  have ha := numerator_eq f hf n
  change (numerator f n:ℝ) = (D:ℝ)*∑ i ∈ range n,t i at ha
  have hsplit : (z:ℝ)*D = (A:ℝ)+(q:ℝ)*D*T := by
    dsimp only [A]; push_cast
    rw [ha,← hz,← hsum]; ring
  have hub := mul_le_mul_of_nonneg_left ht (mul_pos hq' hd).le
  change (q:ℝ)*D*T ≤ (q:ℝ)*D*(nextDen f n:ℝ)⁻¹ at hub
  have hbound : (q:ℝ)*D*T < gap q f n :=
    hub.trans_lt (by rw [← div_eq_mul_inv,div_lt_iff₀ he]; exact_mod_cast hcert)
  have hgap : (A:ℝ)+(gap q f n:ℝ) = ((v:ℝ)+1)*D := by exact_mod_cast gap_identity q f n
  have hdv : (v:ℝ)*D ≤ A := by exact_mod_cast Nat.div_mul_le_self A D
  have hpos' := mul_pos (mul_pos hq' hd) hpos
  have lo : (v:ℝ)<z := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  have hi : (z:ℝ)<(v:ℝ)+1 := (mul_lt_mul_iff_left₀ hd).mp (by linarith)
  have loi : (v:ℤ)<z := by exact_mod_cast lo
  have hii : z<(v:ℤ)+1 := by exact_mod_cast hi
  omega

theorem irrational_of_certificates {f : ℕ → ℕ} (hf : Monotone f)
    (hw : ∀ q : ℕ, 0<q → ∃ n, certificate q f n) : Irrational (Erdos270.series f) := by
  by_contra hr
  obtain ⟨r,hr⟩ := not_not.mp hr
  obtain ⟨n,hn⟩ := hw r.den (Rat.den_pos r)
  apply excludes_integer hf (Rat.den_pos r) hn r.num
  rw [← hr,mul_comm]
  exact_mod_cast Rat.mul_den_eq_num r

end Erdos270Modular

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1.H3 := by
  intro f hf q n hq hc z
  exact Erdos270Modular.excludes_integer hf hq hc z
