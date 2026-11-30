import DirectedCounts

/-! Finite kernel replay of the directed-walk counts. -/

namespace BlankPrefix

abbrev DirectedTally := ℕ × ℕ × ℕ × ℕ

def addTally (a b : DirectedTally) : DirectedTally :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)

def recordBucket (count : DirectedTally) (result : Option ℕ) : DirectedTally :=
  match result with
  | some 1 => (count.1+1,count.2.1,count.2.2.1,count.2.2.2)
  | some 2 => (count.1,count.2.1+1,count.2.2.1,count.2.2.2)
  | some 3 => (count.1,count.2.1,count.2.2.1+1,count.2.2.2)
  | some 4 => (count.1,count.2.1,count.2.2.1,count.2.2.2+1)
  | _ => count

/-- Fix the first free row and enumerate the 25^3 remaining triples. -/
def directedBlock (a : Fin 25) : DirectedTally :=
  (List.finRange 25).foldl (fun subtotal b =>
    (List.finRange 25).foldl (fun subtotal c =>
      (List.finRange 25).foldl (fun subtotal d =>
        recordBucket subtotal (tableBucket (a,b,c,d))) subtotal) subtotal) (0,0,0,0)

def directedTotal : DirectedTally :=
  (List.finRange 25).foldl (fun subtotal a => addTally subtotal (directedBlock a)) (0,0,0,0)

end BlankPrefix
