import DirectedCounts

/-! Enumerate the certified fresh-tape test on the encoded blank tables. -/

open BlankPrefix

def main : IO Unit := do
  let mut counts : Array Nat := #[0,0,0,0,0]
  for a in List.finRange 25 do
    for b in List.finRange 25 do
      for c in List.finRange 25 do
        for d in List.finRange 25 do
          let raw : EncodedRows := (a,b,c,d)
          if let some j := tableBucket raw then
            if outcomeFrom (summarize raw) 1 1 4=0 then
              throw (IO.userError "overlap with an entirely blank cycle")
            if j=0 || j>4 then throw (IO.userError "invalid silent prefix length")
            counts := counts.modify j (·+1)
  IO.println s!"straight\t{counts.foldl (·+·) 0}"
  for j in [1,2,3,4] do
    IO.println s!"{j}\t{counts[j]!}"
