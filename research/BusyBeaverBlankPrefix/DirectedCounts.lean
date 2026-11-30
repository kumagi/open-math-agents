import FiveCounts
import Straight

/-! Applying the fresh-tape certificate to all five-state blank tables. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

def findMark (M : FiveMachine) (start : Fin 5) : ℕ → Option (Fin 5 × Dir × ℕ)
  | 0 => none
  | fuel+1 =>
    match M start 0 with
    | some (some next,cmd) =>
      if cmd.symbol=0 then
        (findMark M next fuel).map fun (state,dir,steps) => (state,dir,steps+1)
      else some (start,cmd.dir,0)
    | _ => none

private theorem findMark_sound {M : FiveMachine} {start state : Fin 5} {d : Dir} {j fuel : ℕ}
    (h : findMark M start fuel=some (state,d,j)) :
    silentFrom M start j=some state := by
  induction fuel generalizing start state d j with
  | zero => simp [findMark] at h
  | succ n ih =>
    cases he : M start 0 with
    | none => simp [findMark,he] at h
    | some entry =>
      obtain ⟨q,⟨a,b⟩⟩ := entry
      cases q with
      | none => simp [findMark,he] at h
      | some q =>
        by_cases ha : a=0
        · subst a
          simp only [findMark,he] at h
          obtain ⟨⟨next,dir,k⟩,hp,hk⟩ := Option.map_eq_some_iff.mp h
          cases hk
          have hs : silent M start=some q := by
            simp [silent,show (default:Fin 2)=0 from rfl,he]
          rw [silentFrom_succ_front,hs,Option.bind_some]
          exact ih hp
        · have hp : (start,b,0)=(state,d,j) := Option.some.inj (by simpa [findMark,he,ha] using h)
          cases hp
          rfl

/-- The number of silent steps before a successful fresh-tape certificate. -/
def directedBucket (M : FiveMachine) : Option ℕ :=
  match findMark M 0 5 with
  | none => none
  | some (q,d,j) => if (walk (directed M d) q 5).isSome then some j else none

theorem directedBucket_sound {M : FiveMachine} {j : ℕ}
    (h : directedBucket M=some j) : ¬ M.IsHalting := by
  unfold directedBucket at h
  cases he : findMark M 0 5 with
  | none => simp [he] at h
  | some value =>
    obtain ⟨q,d,k⟩ := value
    by_cases hs : (walk (directed M d) q 5).isSome
    · have hpre : M.multiStep (Machine.init []) k=some (blankCfg q) :=
        multistep_of_silentFrom (findMark_sound he)
      exact not_halting_of_directed_walk d hpre (by simpa only [Fintype.card_fin] using hs)
    · simp [he,hs] at h

private theorem findMark_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0)
    (q : Fin 5) (n : ℕ) : findMark M q n=findMark M' q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [findMark,findMark,h]
    cases he : M' q 0
    · rfl
    · rename_i entry
      obtain ⟨w,cmd⟩ := entry
      cases w <;> simp [ih]

private theorem directed_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0) (d : Dir) :
    directed M d = directed M' d := by
  funext q
  change (M q 0).bind _ = (M' q 0).bind _
  rw [h]

theorem directedBucket_congr {M M' : FiveMachine} (h : ∀ q, M q 0=M' q 0) :
    directedBucket M=directedBucket M' := by
  unfold directedBucket
  rw [findMark_congr h]
  cases he : findMark M' 0 5
  · rfl
  · rename_i result
    obtain ⟨q,d,j⟩ := result
    simp only [directed_congr h]

/-- The chosen read-one rows are irrelevant to this predicate. -/
def tableBucket (raw : EncodedRows) : Option ℕ :=
  directedBucket (complete raw fun _ => 0)

theorem directed_completion {raw : EncodedRows} {j : ℕ} (marked : MarkedRows)
    (h : tableBucket raw=some j) : ¬ (complete raw marked).IsHalting := by
  apply directedBucket_sound (j := j)
  rw [directedBucket_congr (M := complete raw marked) (M' := complete raw fun _ => 0) (fun _ => rfl)]
  exact h

end BlankPrefix

#print axioms BlankPrefix.directedBucket_sound
#print axioms BlankPrefix.directed_completion
