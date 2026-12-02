import BinaryOrders
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-! Long intervals of matching binary choices force a Liouville difference. -/
namespace Erdos270Binary
open Finset Plateau270 Erdos270Modular

private def D (K : ℕ) := (3*K+4).factorial
private def num (b : ℕ → Bool) (K : ℕ) :=
  ∑ i ∈ range (2*K+1), D K / P i (order b (i+1))

private lemma divides (b : ℕ → Bool) {K i : ℕ} (hi : i<2*K+1) :
    P i (order b (i+1)) ∣ D K := by
  let m := order b (i+1)
  have h : i+1+m ≤ 3*K+4 := by dsimp [m,order]; split_ifs <;> omega
  apply dvd_trans _ (Nat.factorial_dvd_factorial h)
  rw [← Nat.factorial_mul_ascFactorial]
  exact dvd_mul_left _ _

private lemma num_eq (b : ℕ → Bool) (K : ℕ) :
    (num b K:ℝ)=(D K:ℝ)*∑ i ∈ range (2*K+1), term i (order b (i+1)) := by
  unfold num
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  unfold term
  rw [Nat.cast_div (divides b (mem_range.mp hi)) (by exact_mod_cast (ppos _ _).ne'),div_eq_mul_inv]

private def splice (b c : ℕ → Bool) (K j : ℕ) : Bool :=
  if j ≤ K then b j else c j

private lemma tail_split (b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ range n, term i (order b (i+1)))+
      (∑' i, term (i+n) (order b (i+n+1)))=Erdos270.series (order b) := by
  have ho : 2 ≤ order b (n+1) := by unfold order; omega
  have hs := (tail_bounds (order b) (order_monotone _) ho).1.sum_add_tsum_nat_add n
  rwa [series_eq]

private lemma splice_rational (b c : ℕ → Bool) (K : ℕ) :
    Erdos270.series (order (splice b c K))-Erdos270.series (order c) =
    ((num (splice b c K) K:ℝ)-num c K)/(D K:ℝ) := by
  let a := splice b c K
  have ht (j : ℕ) (hj : 2*K+2 ≤ j) : order a j = order c j := by
    have h : K < j/2 := by omega
    simp [a,order,splice,not_le.mpr h]
  have he : (∑' i, term (i+(2*K+1)) (order a (i+(2*K+1)+1))) =
      ∑' i, term (i+(2*K+1)) (order c (i+(2*K+1)+1)) :=
    tsum_congr fun i => congrArg _ (ht _ (by omega))
  have ha := tail_split a (2*K+1)
  have hc := tail_split c (2*K+1)
  rw [← he] at hc
  have hd : 0<(D K:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply (eq_div_iff hd.ne').mpr
  change (Erdos270.series (order a)-Erdos270.series (order c))*_=_
  rw [num_eq,num_eq]
  nlinarith only [ha,hc,congrArg (fun x : ℝ => x*(D K:ℝ)) ha,congrArg (fun x : ℝ => x*(D K:ℝ)) hc]

private lemma tail_large (b : ℕ → Bool) (J : ℕ) :
    (2*J+2)^(J+1) ≤ nextDen (order b) (2*J) := by
  have h : J+1 ≤ order b (2*J+1)-1 := by rw [order_odd]; split_ifs <;> omega
  unfold nextDen P
  exact (Nat.pow_le_pow_right (by omega) h).trans
    ((Nat.pow_succ_le_ascFactorial _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))

private lemma gap_close {a b : ℕ → Bool} {J : ℕ} (he : ∀ j<J,a j=b j) :
    |Erdos270.series (order a)-Erdos270.series (order b)| ≤ ((2*J+2:ℕ)^ (J+1):ℝ)⁻¹ := by
  let n := 2*J
  have hlo (d : ℕ → Bool) : 2 ≤ order d (n+1) := by unfold order; omega
  have range_bound (d : ℕ → Bool) :
      let err := ∑' i, term (i+n) (order d (i+n+1))
      0 ≤ err ∧ err ≤ ((2*J+2:ℕ)^(J+1):ℝ)⁻¹ := by
    obtain ⟨_,hp,hu⟩ := tail_bounds (order d) (order_monotone d) (hlo d)
    exact ⟨hp.le,hu.trans (inv_anti₀ (by positivity) (by exact_mod_cast tail_large d J))⟩
  have hhead : (∑ i ∈ range n, term i (order a (i+1))) =
      ∑ i ∈ range n, term i (order b (i+1)) := by
    apply sum_congr rfl
    intro i hi
    rw [order_prefix_congr he (by have := mem_range.mp hi; dsimp [n] at this; omega : i+1≤2*J)]
  have h₁ := tail_split a n
  have h₂ := tail_split b n
  rw [hhead] at h₁
  obtain ⟨h₃,h₄⟩ := range_bound a
  obtain ⟨h₅,h₆⟩ := range_bound b
  apply abs_le.mpr
  constructor <;> linarith

private lemma denominator_power_lt {K J m : ℕ} (hbase : 3*K+4≤2*J+2)
    (hexp : (3*K+4)*m≤J) :
    (D K)^m < (2*J+2)^(J+1) := by
  calc
    (D K)^m ≤ ((3*K+4)^(3*K+4))^m := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = (3*K+4)^((3*K+4)*m) := (pow_mul ..).symm
    _ ≤ (2*J+2)^J := (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) hexp)
    _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

/-- The two streams may differ with either sign. Only the existence of long
common windows and a further actual difference is required. -/
theorem liouville_of_matching_windows {b c : ℕ → Bool}
    (hg : ∀ m : ℕ, ∃ K J : ℕ, 3*K+4≤2*J+2 ∧ (3*K+4)*m≤J ∧
      (∀ j, K<j → j<J → b j=c j) ∧ (∃ t>K, b t≠c t)) :
    Liouville (Erdos270.series (order b)-Erdos270.series (order c)) := by
  intro m
  obtain ⟨K,J,hbase,hexp,hgap,t,ht,hne⟩ := hg m
  let a := splice b c K
  have hr := splice_rational b c K
  have ha : b ≠ a := by
    intro h
    exact hne (by simpa [a,splice,not_le.mpr ht] using congrFun h t)
  have he : ∀ j<J, b j=a j := by
    intro j hj
    by_cases h : j≤K
    · simp [a,splice,h]
    · simpa [a,splice,h] using hgap j (by omega) hj
  have hden : 1 < D K := by
    exact (by decide : 1 < 2 + 0).trans_le (Nat.factorial_le (by omega : 2≤3*K+4))
  refine ⟨(num a K:ℤ)-num c K,(D K:ℤ),by exact_mod_cast hden,?_,?_⟩
  · push_cast
    rw [← hr]
    intro h
    exact ha (injective_series (by linarith))
  · push_cast
    rw [← hr,sub_sub_sub_cancel_right,one_div]
    refine (gap_close he).trans_lt (inv_strictAnti₀ (by positivity) ?_)
    exact_mod_cast denominator_power_lt hbase hexp

#print axioms liouville_of_matching_windows
end Erdos270Binary
