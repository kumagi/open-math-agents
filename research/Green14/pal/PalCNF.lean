import PalMirror
import Std.Tactic.BVDecide.LRAT.Checker

/-! Canonical DIMACS ordering without changing satisfiability. -/

namespace GreenSparse

open Std.Sat

def signedLiteral (lit : Literal ℕ) : ℤ :=
  if lit.2 then (lit.1 : ℤ)+1 else -((lit.1 : ℤ)+1)

def orbitLiterals (n length : ℕ) (want : Bool) (p : ℕ × ℕ) : CNF.Clause ℕ :=
  (List.range length).map fun t => (orbit n (p.1+t*p.2),want)

def rawClauses (n : ℕ) : List (CNF.Clause ℕ) :=
  (progressionRows n 3).map (orbitLiterals n 3 false) ++
    (progressionRows n 19).map (orbitLiterals n 19 true)

def tidyClause (c : CNF.Clause ℕ) : CNF.Clause ℕ :=
  (c.mergeSort fun a b => decide (signedLiteral a ≤ signedLiteral b)).eraseDups

def palCNF (n : ℕ) : CNF ℕ :=
  let cs := (rawClauses n).map tidyClause
  ⟨((cs.mergeSort fun a b =>
        compare (a.map signedLiteral) (b.map signedLiteral) != .gt).eraseDups).toArray⟩

private theorem tidyClause_eval (a : ℕ → Bool) (c : CNF.Clause ℕ) :
    CNF.Clause.eval a (tidyClause c) = CNF.Clause.eval a c := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.Clause.eval, List.any_eq_true, tidyClause,
    List.mem_eraseDups, List.mem_mergeSort]

private theorem eval_orbit (n length : ℕ) (want : Bool) (v : ℕ → Bool) :
    CNF.Clause.eval v ∘ orbitLiterals n length want = orbitClause n length want v := by
  funext p
  simp only [Function.comp_apply, CNF.Clause.eval, orbitLiterals, List.any_map,
    orbitClause, fromOrbits]
  rfl

private theorem rawClauses_eval (n : ℕ) (v : ℕ → Bool) :
    (rawClauses n).all (CNF.Clause.eval v) = orbitFormula n v := by
  simp only [rawClauses, List.all_append, List.all_map, eval_orbit, orbitFormula]

theorem palCNF_sat_iff (n : ℕ) (v : ℕ → Bool) :
    (palCNF n).Sat v ↔ orbitFormula n v = true := by
  unfold CNF.Sat CNF.eval palCNF
  simp only [List.all_toArray, List.all_eq_true, List.mem_eraseDups, List.mem_mergeSort,
    List.mem_map]
  constructor
  · intro h
    have he : (rawClauses n).all (CNF.Clause.eval v) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      have hop := h (tidyClause c) ⟨c,hc,rfl⟩
      simpa only [tidyClause_eval] using hop
    simpa only [rawClauses_eval] using he
  · intro h c hc
    obtain ⟨orig,ho,rfl⟩ := hc
    have he : (rawClauses n).all (CNF.Clause.eval v) = true := by
      simpa only [rawClauses_eval] using h
    rw [tidyClause_eval]
    exact List.all_eq_true.mp he _ ho

theorem no_pal_of_unsat {n : ℕ} (h : (palCNF n).Unsat) : ¬ PalGood n := by
  intro hp
  obtain ⟨v,hv⟩ := (exists_formula_iff n).mpr hp
  exact Bool.false_ne_true ((h v).symm.trans ((palCNF_sat_iff n v).mpr hv))

end GreenSparse

#print axioms GreenSparse.palCNF_sat_iff
#print axioms GreenSparse.no_pal_of_unsat
