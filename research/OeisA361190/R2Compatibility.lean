import R2Reference
import ExactDecomposition

namespace A361190

open Finset
open OMA.S_oeis_a361190 (a)

private noncomputable def r2Kernel : ℕ → Site → Site → ℝ :=
  Nat.rec (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepWeight x (i,j)*tail (i,j) y)

private theorem r2Kernel_eq : r2Kernel = kernel := by
  funext n x y
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [kernel_succ]
    change (∑ i ∈ range (y.1+n+1), ∑ j ∈ range (x.2+3), stepWeight x (i,j)*r2Kernel n (i,j) y) = _
    simp_rw [ih]

theorem registered_h1 : OMA.R_oeis_a361190_R2.H1 := by
  change ∀ M n : ℕ,
    let S := ∑ r ∈ range M, ∑ s ∈ range M,
      enterWeight r * r2Kernel n (r,0) (0,s) * exitWeight s
    S ≤ (a (n+1):ℝ)/(2:ℝ)^(6*(n+1)) ∧
      (a (n+1):ℝ)/(2:ℝ)^(6*(n+1)) ≤ S+(64/((M:ℝ)+1))*r2Kernel (n+2) (0,0) (0,0)
  rw [r2Kernel_eq]
  exact endpoint_estimate

end A361190

#print axioms A361190.registered_h1
