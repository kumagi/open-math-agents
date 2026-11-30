import PosBridge

namespace A361190

open Finset
open OMA.S_oeis_a361190 (a pos)

def index : Letter → Fin 3
  | .up => 0
  | .down => 1
  | .left => 2

@[simp] theorem index_letter (i : Fin 3) : index (letter i) = i := by
  fin_cases i <;> rfl

@[simp] theorem letter_index (l : Letter) : letter (index l) = l := by
  cases l <;> rfl

def listedWords (L : ℕ) : (Fin L → Fin 3) ≃ List.Vector Letter L where
  toFun w := ⟨List.ofFn (fun i => letter (w i)), by simp⟩
  invFun v i := index (v.get i)
  left_inv w := by
    funext i
    simp [List.Vector.get]
  right_inv v := by
    apply Subtype.ext
    change List.ofFn (fun i => letter (index (v.get i))) = v.toList
    simp only [letter_index]
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]

abbrev RegisteredExcursion (L : ℕ) :=
  {w : Fin L → Fin 3 // (∀ k ≤ L, 0 ≤ (pos w k).2 ∧ (pos w k).2 ≤ (pos w k).1) ∧
    pos w L = (0,0)}

abbrev ListedExcursion (L : ℕ) :=
  {w : List.Vector Letter L // stays 0 0 w.toList ∧ endpoint 0 0 w.toList = (0,0)}

def excursionEquiv (L : ℕ) : RegisteredExcursion L ≃ ListedExcursion L :=
  (listedWords L).subtypeEquiv (fun w => by
    exact (stays_iff_pos w).symm.and (closed_iff_pos w).symm)

theorem a_eq_card_listed (n : ℕ) : a n = Nat.card (ListedExcursion (4*n)) := by
  rw [← Nat.card_congr (excursionEquiv (4*n)), Nat.card_eq_fintype_card]
  unfold a
  symm
  apply Fintype.card_ofFinset

end A361190

#print axioms A361190.a_eq_card_listed
