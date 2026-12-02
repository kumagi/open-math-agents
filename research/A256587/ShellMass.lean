import Mathlib

/-! The finite local factors for the signed, ordered three-square count. -/
namespace A256587Mass

def triples := (List.range 16).flatMap fun x => (List.range 16).flatMap fun y =>
  (List.range 16).map fun z => (x,y,z)

def admissible (n j : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  (t.1^2+t.2.1^2+t.2.2^2)%32 == (16*n+3+8*j)%32

def selected (j : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  t.1^2%16+t.2.1^2%16+t.2.2^2%16 == 3+8*j && (t.2.1^2/16)%2 == 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem local_factors : ∀ n : Fin 2, ∀ j : Fin 4,
    (triples.filter (admissible n j)).length=128 ∧
    (triples.filter fun t => admissible n j t && selected j t).length=
      16*(Nat.choose 3 j) := by
  decide +kernel

theorem parity_index (n j : ℕ) : (16*n+3+8*j)%32=(16*(n%2)+3+8*j)%32 := by omega

#print axioms local_factors
#print axioms parity_index
end A256587Mass
