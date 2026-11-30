import NineDecision

/-! Count all blank tables accepted by the sharp nine-position verifier. -/

def main : IO Unit := do
  let mut count := 0
  for a in List.finRange 25 do
    for b in List.finRange 25 do
      for c in List.finRange 25 do
        for d in List.finRange 25 do
          if BlankPrefix.shortBlankTable (a,b,c,d) then
            count := count+1
  IO.println count
