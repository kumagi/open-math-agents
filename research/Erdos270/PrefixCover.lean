import StaircaseDimension

/-! Factorial cancellations in the exact level-by-level interval cover. -/
namespace Erdos270PrefixCover
open Nat

theorem hull_count_product (m a j : ℕ) :
    (m+j).choose j * (m+2).factorial * j.factorial *
      (m+1+j).ascFactorial (a+1) =
    (m+1)*(m+2)*(m+1+j+a).factorial := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ m + j by omega)
  rw [show m+j-j=m by omega] at hc
  have hf := Nat.factorial_mul_ascFactorial (m+j) (a+1)
  rw [show m+j+1=m+1+j by omega, show m+j+(a+1)=m+1+j+a by omega] at hf
  calc
    _ = (m+1)*(m+2)*(((m+j).choose j*j.factorial*m.factorial)*
        (m+1+j).ascFactorial (a+1)) := by rw [factorial_succ (m+1), factorial_succ m]; ring
    _ = _ := by rw [hc,hf]

theorem plateau_difference (n h : ℕ) :
    ((n.factorial:ℚ)/(n+h+1).factorial) -
      ((n+1).factorial:ℚ)/(n+h+2).factorial =
    (h+1)*(n.factorial:ℚ)/(n+h+2).factorial := by
  rw [Nat.factorial_succ (n+h+1),Nat.factorial_succ n]
  push_cast
  field_simp
  ring

#print axioms hull_count_product
#print axioms plateau_difference
end Erdos270PrefixCover
