import OMAStatements.S_oeis_a361190
import WordBlocks

namespace A361190

open Finset
open OMA.S_oeis_a361190 (pos step)

def letter (i : Fin 3) : Letter := ![.up, .down, .left] i

def slack : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun p := (p.2, p.1-p.2)
  map_zero' := by rfl
  map_add' p q := by
    ext
    · rfl
    · simp; ring

def delta : Letter → ℤ × ℤ
  | .up => (1, 0)
  | .down => (-1, 2)
  | .left => (0, -1)

theorem delta_letter (i : Fin 3) : delta (letter i) = slack (step i) := by
  fin_cases i <;> rfl

theorem endpoint_cons (x y : ℤ) (a : Letter) (w : List Letter) :
    endpoint x y (a :: w) = endpoint (x + (delta a).1) (y + (delta a).2) w := by
  cases a <;> simp [endpoint, delta, sub_eq_add_neg]

theorem stays_cons (x y : ℤ) (a : Letter) (w : List Letter) :
    stays x y (a :: w) ↔ allowed x y ∧ stays (x + (delta a).1) (y + (delta a).2) w := by
  cases a <;> simp [stays, delta, sub_eq_add_neg]

theorem endpoint_sum (x y : ℤ) (w : List Letter) :
    endpoint x y w = (x,y) + (w.map delta).sum := by
  induction w generalizing x y with
  | nil => simp [endpoint]
  | cons a w ih =>
    rw [endpoint_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    rfl

theorem stays_iff_prefix (x y : ℤ) (w : List Letter) :
    stays x y w ↔ ∀ k ≤ w.length,
      allowed (endpoint x y (w.take k)).1 (endpoint x y (w.take k)).2 := by
  induction w generalizing x y with
  | nil => simp [stays, endpoint]
  | cons a w ih =>
    rw [stays_cons, ih]
    constructor
    · intro h k hk
      cases k with
      | zero => exact h.1
      | succ k =>
        rw [List.take_succ_cons, endpoint_cons]
        exact h.2 k (by simpa using hk)
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      intro k hk
      simpa only [List.take_succ_cons, endpoint_cons] using h (k+1) (by simpa using hk)

theorem endpoint_take_eq_pos {L : ℕ} (w : Fin L → Fin 3) (k : ℕ) :
    endpoint 0 0 ((List.ofFn (fun i => letter (w i))).take k) = slack (pos w k) := by
  rw [endpoint_sum, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  change (0 : ℤ×ℤ) + _ = _
  rw [zero_add]
  simp only [Function.comp_apply, delta_letter, pos, map_sum, ← sum_filter]

/-- The word legality predicate matches the inequalities in the registered definition. -/
theorem stays_iff_pos {L : ℕ} (w : Fin L → Fin 3) :
    stays 0 0 (List.ofFn (fun i => letter (w i))) ↔
      ∀ k ≤ L, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1 := by
  simp only [stays_iff_prefix, List.length_ofFn, endpoint_take_eq_pos, allowed]
  change (∀ k ≤ L, 0 ≤ (pos w k).2 ∧ 0 ≤ (pos w k).1 - (pos w k).2) ↔ _
  simp only [sub_nonneg]


theorem closed_iff_pos {L : ℕ} (w : Fin L → Fin 3) :
    endpoint 0 0 (List.ofFn (fun i => letter (w i))) = (0,0) ↔ pos w L = (0,0) := by
  have h : (List.ofFn (fun i => letter (w i))).take L = List.ofFn (fun i => letter (w i)) :=
    List.take_of_length_le (by simp)
  rw [← h, endpoint_take_eq_pos]
  change ((pos w L).2, (pos w L).1 - (pos w L).2) = (0,0) ↔ _
  rcases hp : pos w L with ⟨x,y⟩
  simp only [Prod.mk.injEq]
  omega

theorem endpoint_counts (x y : ℤ) (w : List Letter) :
    endpoint x y w =
      (x + (w.count .up : ℤ) - (w.count .down : ℤ),
       y + 2*(w.count .down : ℤ) - (w.count .left : ℤ)) := by
  induction w generalizing x y with
  | nil => simp [endpoint]
  | cons a w ih =>
    cases a <;> simp [endpoint, ih, Nat.cast_add] <;> omega

theorem counts_eq_length (w : List Letter) :
    w.count .up + w.count .down + w.count .left = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp <;> omega

/-- A closed length-4n word has exactly n up steps, n down steps and 2n left steps. -/
theorem closed_counts {w : List Letter} {n : ℕ} (hlen : w.length = 4*n)
    (hclose : endpoint 0 0 w = (0,0)) :
    w.count .up = n ∧ w.count .down = n ∧ w.count .left = 2*n := by
  rw [endpoint_counts, Prod.mk.injEq] at hclose
  have h := counts_eq_length w
  omega

end A361190

#print axioms A361190.stays_iff_pos

#print axioms A361190.closed_counts
#print axioms A361190.closed_iff_pos
