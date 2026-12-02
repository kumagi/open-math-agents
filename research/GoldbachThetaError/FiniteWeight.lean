import FiniteBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
namespace GoldbachPrimeBlocks
open Finset

def term (d : ℕ) : ℕ :=
  if 2 ≤ d ∧ Odd d then highLog d / Nat.totient d + 1 else 0

def weightBound : ℕ → ℕ
  | 0 => 0
  | i+1 => weightBound i + term (i+1)

theorem weightBound_eq (t : ℕ) : weightBound t = ∑ d ∈ range (t+1), term d := by
  induction t with
  | zero => simp [weightBound,term]
  | succ k ih => rw [weightBound,ih, sum_range_succ (n := k+1)]

private theorem term_upper {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) :
    (scale:ℝ) * (|(ArithmeticFunction.moebius d : ℝ)| * Real.log d / Nat.totient d) ≤ term d := by
  have hφ : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
  have hφ' : 0 < (Nat.totient d : ℝ) := by exact_mod_cast hφ
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have ha := mul_le_mul_of_nonneg_right hm (Real.log_natCast_nonneg d)
  have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg scale (α := ℝ))
  have hc := (scaled_log (by omega : 0 < d)).2
  have hint : highLog d < (highLog d / d.totient + 1)*d.totient :=
    (Nat.div_lt_iff_lt_mul hφ).mp (by omega)
  have hi : (highLog d:ℝ) ≤ ((highLog d / d.totient : ℕ)+1:ℕ)* (d.totient:ℝ) := by exact_mod_cast hint.le
  push_cast at hi
  rw [← mul_div_assoc, div_le_iff₀ hφ']
  simp only [term, if_pos (And.intro hd ho)]
  simpa only [Nat.cast_add,Nat.cast_one] using
    (hb.trans (by simpa only [one_mul] using hc.trans hi))

theorem weight_upper (D t : ℕ) (ht : D ≤ t) :
    (scale:ℝ) * (∑ d ∈ (Icc 2 D).filter Odd, |(ArithmeticFunction.moebius d:ℝ)| *
      Real.log d / Nat.totient d) ≤ weightBound t := by
  rw [weightBound_eq,Nat.cast_sum,mul_sum]
  apply le_trans (sum_le_sum (fun d hd => term_upper (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2))
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have hh := (mem_Icc.mp (mem_filter.mp hd).1).2
    exact mem_range.mpr (by omega)
  · intros; positivity

def cutoff (a b : ℕ) := Nat.sqrt (b / a.sqrt.sqrt)
theorem cutoff_le {a b n : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n) (hb : n ≤ b) :
    Nat.sqrt (n / n.sqrt.sqrt) ≤ cutoff a b := by
  apply Nat.sqrt_le_sqrt
  have h : 1 ≤ a.sqrt := Nat.le_sqrt.mpr (by omega)
  have h' : 1 ≤ a.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  exact Nat.div_le_div hb (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt ha')) (by omega)

def target (n : ℕ) : Prop :=
  |Chebyshev.theta n - (n:ℝ)| *
    (∑ d ∈ (Icc 2 (cutoff n n)).filter Odd, |(ArithmeticFunction.moebius d:ℝ)| *
      Real.log d / Nat.totient d) ≤ (n:ℝ)/24

theorem target_of_good {a b n w : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n) (hb : n ≤ b)
    (hg : good n w) (hw : weightBound (cutoff a b) ≤ w) : target n := by
  have hh := weight_upper _ _ (cutoff_le ha ha' hb)
  have hh' := hh.trans (show (weightBound (cutoff a b):ℝ) ≤ w by exact_mod_cast hw)
  have h := mul_le_mul_of_nonneg_left hh' (abs_nonneg (Chebyshev.theta n-(n:ℝ)))
  unfold good at hg
  unfold target cutoff
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<scale by norm_num [scale])).mp
  nlinarith only [h,hg]

end GoldbachPrimeBlocks
