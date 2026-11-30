import NearPal
import Std.Tactic.BVDecide.LRAT.Parser

open GreenSparse Std.Tactic.BVDecide

def main (args : List String) : IO UInt32 := do
  let [mode, length, dimacs, proof] := args
    | throw <| IO.userError "usage: check-pal-lrat pal|near LENGTH DIMACS LRAT"
  let some n := length.toNat?
    | throw <| IO.userError "expected a natural board length"
  let (formula, variableCount) ← match mode with
    | "pal" => pure (palCNF n, (n+1)/2)
    | "near" => pure (nearCNF n, n+n/2)
    | _ => throw <| IO.userError "expected pal or near"
  let header := s!"p cnf {variableCount} {formula.clauses.size}"
  let lines := formula.clauses.toList.map fun clause =>
    String.intercalate " " ((clause.map (toString ∘ signedLiteral)) ++ ["0"])
  let expected := String.intercalate "\n" (header::lines) ++ "\n"
  let actual ← IO.FS.readFile dimacs
  unless actual == expected do
    throw <| IO.userError "the DIMACS file differs from the Lean orbit formula"
  let actions ← LRAT.loadLRATProof proof
  unless LRAT.check actions formula do
    throw <| IO.userError "Lean LRAT checker rejected the proof"
  IO.println s!"{mode}\t{n}\t{formula.clauses.size}\t{actions.size}\tverified"
  return 0
