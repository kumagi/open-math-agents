import HalfLinearBase

/-! Single-site series changes and the arithmetic obstruction in the
rational Riccati argument for periodic half-linear orders. -/
namespace Erdos270Binary
open Nat

theorem periodic_pair_difference (b : ℕ → Bool) (k : ℕ) :
    ((factorial (2*k+1):ℚ)/factorial (3*k+3))-
      ((factorial (2*k+1):ℚ)/factorial (2*k+1+order b (2*k+1))) =
    if b k then (3/2:ℚ)*(factorial (2*k+2):ℚ)/factorial (3*k+4) else 0 := by
  rw [order_odd]
  cases hb : b k with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,add_zero]
    rw [show 2*k+1+(k+2)=3*k+3 by omega,sub_self]
  | true =>
    simp only [↓reduceIte]
    rw [show 2*k+1+(k+2+1)=3*k+4 by omega]
    exact ceiling_difference k

theorem riccati_at_zero (n : ℕ) : (-1/2-(n:ℚ))^2 ≠ 1/9 := by
  have h : (0:ℚ)≤n := by positivity
  nlinarith [sq_nonneg (n:ℚ)]

#print axioms periodic_pair_difference
#print axioms riccati_at_zero
end Erdos270Binary
