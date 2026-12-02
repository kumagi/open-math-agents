import Mathlib

/-! Associative combination of sorted blocks with an odd middle position. -/
namespace A256587MedianProduct

@[ext] structure Block (R : Type*) where
  single : R
  odd : R
  firstOdd : R
  lastOdd : R
  median : R

def join {R : Type*} [Semiring R] (l r : Block R) : Block R where
  single := l.single+r.single
  odd := l.odd+r.odd
  firstOdd := l.firstOdd+r.firstOdd+l.odd*r.single
  lastOdd := l.lastOdd+r.lastOdd+l.single*r.odd
  median := l.median+r.median+l.lastOdd*r.single+l.single*r.firstOdd

theorem join_assoc {R : Type*} [Semiring R] (a b c : Block R) :
    join (join a b) c = join a (join b c) := by
  ext <;> simp only [join,add_assoc] <;> noncomm_ring

#print axioms join_assoc
end A256587MedianProduct
