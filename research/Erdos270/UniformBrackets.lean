import BinaryOrders
import FareyPrefix
import Mathlib.Data.Nat.Bits

/-! Finite Farey certificates that cover all binary choices simultaneously. -/
namespace Erdos270Binary
open Finset Erdos270Modular

private def code : ℕ → (ℕ → Bool) → ℕ
  | 0,_ => 0
  | n+1,b => Nat.bit (b 0) (code n (fun i => b (i+1)))

private lemma code_lt (n : ℕ) (b : ℕ → Bool) : code n b<2^n := by
  induction n generalizing b with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (fun i => b (i+1))
    rw [code,Nat.bit_val,pow_succ]
    cases b 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private lemma code_bits (n : ℕ) (b : ℕ → Bool) {i : ℕ} (hi : i<n) :
    (code n b).testBit i=b i := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [code,Nat.testBit_zero,Nat.bit_val]
      cases b 0 <;> simp
    | succ i =>
      rw [code,Nat.testBit_bit_succ]
      exact ih (fun j => b (j+1)) (by omega)

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving Inhabited

def Valid (L Q w : ℕ) (v : Box) : Prop :=
  let n := 2*L-1
  let f := order w.testBit
  let A := numerator f n
  let D := denominator f n
  let T := nextDen f n
  0<v.b ∧ v.b*v.c=v.a*v.d+1 ∧ v.a*D≤v.b*A ∧
    v.d*(A*T+D)<v.c*D*T ∧ Q≤v.b+v.d

instance (L Q w : ℕ) (v : Box) : Decidable (Valid L Q w v) := by unfold Valid; infer_instance

theorem uniform_bound (L Q : ℕ) (hL : 0<L)
    (checked : ∀ w<2^L, ∃ v, Valid L Q w v) (bits : ℕ → Bool) {z : ℤ} {q : ℕ}
    (hq : 0<q) (hz : (q:ℝ)*Erdos270.series (order bits)=z) : Q≤q := by
  let w := code L bits
  let n := 2*L-1
  obtain ⟨v,hv⟩ := checked w (code_lt L bits)
  obtain ⟨hb,hd,hl,hu,hQ⟩ := hv
  have he (j : ℕ) (_ : 1≤j) (hj : j≤n+1) : order bits j=order w.testBit j := by
    apply order_prefix_congr (k:=L) (fun i hi => (code_bits L bits hi).symm)
    dsimp [n] at hj
    omega
  obtain ⟨hD,hA,hT⟩ := prefix_congr he (by dsimp [n]; omega : 0<n)
  apply hQ.trans
  apply denominator_of_bracket (order_monotone bits) (n:=n) (a:=v.a) (c:=v.c) _ hb hd _ _ hq hz
  · unfold order; omega
  · rw [hD,hA]; exact hl
  · rw [hD,hA,hT]; exact hu

#print axioms uniform_bound
end Erdos270Binary
