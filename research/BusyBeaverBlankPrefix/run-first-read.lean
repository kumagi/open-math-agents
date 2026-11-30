import ObserveSafe

/-! Classify all blank tables using the actual Lean tape semantics. -/

open BlankPrefix

def main : IO Unit := do
  let mut halts := Array.replicate 10 0
  let mut reads := Array.replicate 45 0
  let mut safe := 0
  for a in List.finRange 25 do
    for b in List.finRange 25 do
      for c in List.finRange 25 do
        for d in List.finRange 25 do
          match observeTable (a,b,c,d) with
          | .unresolved => safe := safe+1
          | .halted n =>
            if n ≥ halts.size then throw (IO.userError "halt outside the horizon")
            halts := halts.modify n (·+1)
          | .readOne n q =>
            if 5*n+q.val ≥ reads.size then throw (IO.userError "read outside the horizon")
            reads := reads.modify (5*n+q.val) (·+1)
  for n in List.range 10 do
    let count := halts[n]!
    if count ≠ 0 then
      IO.println (String.intercalate "\t" ["halts",toString n,toString count])
  for n in List.range 9 do
    let counts := (List.range 5).map fun q => reads[5*n+q]!
    let count := counts.sum
    if count ≠ 0 then
      IO.println (String.intercalate "\t" (["read-one",toString n] ++ counts.map toString ++ [toString count]))
  IO.println (String.intercalate "\t" ["nonhalting",toString safe])
