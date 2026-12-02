/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-! Elementary prerequisites for the standalone jump theorems. The series definition is from Formal Conjectures, Erdős 270. -/
namespace Erdos270
/-- The series $\sum_{n\geq 1} \frac{1}{(n+1)\cdots (n+f(n))}$, indexed from $0$. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

end Erdos270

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
