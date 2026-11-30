import BlankDecision

/-! Count the blank-read certificates by the first free instruction code. -/

namespace BlankPrefix

def blankBlock (a : Fin 25) : ℕ :=
  (List.finRange 25).foldl (fun subtotal b =>
    (List.finRange 25).foldl (fun subtotal c =>
      (List.finRange 25).foldl (fun subtotal d =>
        if certifiedBlankTable (a,b,c,d) then subtotal+1 else subtotal) subtotal) subtotal) 0

def blankTotal : ℕ :=
  (List.finRange 25).foldl (fun subtotal a => subtotal+blankBlock a) 0

end BlankPrefix
