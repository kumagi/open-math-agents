import BlankFinite

/-! Run the certified blank-row verifier over all named tables. -/

def main : IO Unit := IO.println BlankPrefix.blankTotal
