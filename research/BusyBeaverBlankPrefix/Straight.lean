import Remaining
import Mathlib.Data.Fintype.Pigeonhole

/-! A finite certificate for a computation that always moves onto unused tape. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*}

def walk (g : Λ → Option Λ) (q : Λ) : ℕ → Option Λ
  | 0 => some q
  | n+1 => (walk g q n).bind g

private theorem walk_add (g : Λ → Option Λ) (q : Λ) (a b : ℕ) :
    walk g q (a+b) = (walk g q a).bind (fun r => walk g r b) := by
  induction b with
  | zero => cases he : walk g q a <;> simp [walk]
  | succ b ih =>
    rw [← Nat.add_assoc,walk,ih]
    cases he : walk g q a <;> rfl

private theorem walk_none {g : Λ → Option Λ} {q : Λ} {a b : ℕ}
    (h : walk g q a=none) (hab : a≤b) : walk g q b=none := by
  rw [show b=a+(b-a) by omega,walk_add,h]
  rfl

/-- A partial functional graph that runs for its state count can run forever. -/
theorem full_walk_never_exits [Fintype Λ] {g : Λ → Option Λ} {q : Λ}
    (h : (walk g q (Fintype.card Λ)).isSome) : ∀ n, (walk g q n).isSome := by
  have hall (i : Fin (Fintype.card Λ+1)) : (walk g q i.val).isSome := by
    rw [Option.isSome_iff_ne_none]
    intro hi
    have he := walk_none hi (show i.val ≤ Fintype.card Λ by omega)
    simp [he] at h
  let f (i : Fin (Fintype.card Λ+1)) : Λ := (walk g q i.val).get (hall i)
  have hv (i : Fin (Fintype.card Λ+1)) : walk g q i.val=some (f i) :=
    (Option.some_get (hall i)).symm
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have persistence (a b : ℕ) (r : Λ) (hlt : a < b) (ha : walk g q a=some r)
      (hb : walk g q b=some r) : ∀ n, (walk g q n).isSome := by
    let period := b-a
    have hperiod : 0<period := by dsimp [period]; omega
    have hc : walk g r period=some r := by
      rw [show b=a+period by dsimp [period]; omega,walk_add,ha,Option.bind_some] at hb
      exact hb
    have hr (k : ℕ) : walk g q (a+k*period)=some r := by
      induction k with
      | zero => simpa using ha
      | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,walk_add,ih,Option.bind_some,hc]
    intro n
    rw [Option.isSome_iff_ne_none]
    intro hn
    have hle : n ≤ a+n*period := (Nat.le_mul_of_pos_right _ hperiod).trans (Nat.le_add_left _ _)
    have ho := walk_none hn hle
    rw [hr] at ho
    contradiction
  have hlt : i.val < j.val ∨ j.val < i.val := by
    have hn : i.val≠j.val := fun h => hne (Fin.ext h)
    omega
  rcases hlt with hlt|hlt
  · exact persistence i j (f j) hlt ((hv i).trans (congrArg some he)) (hv j)
  · exact persistence j i (f i) hlt ((hv j).trans (congrArg some he.symm)) (hv i)

variable [Inhabited Γ] [Inhabited Λ]

/-- Keep any running blank-read instruction that moves in the given direction. -/
def directed (M : Machine Γ Λ) (d : Dir) (q : Λ) : Option Λ :=
  (M q default).bind fun p => if p.2.dir=d then p.1 else none

def freshCfg (d : Dir) (q : Λ) (trail : ListBlank Γ) : Cfg Γ Λ :=
  match d with
  | .left => ⟨some q,⟨default,default,trail⟩⟩
  | .right => ⟨some q,⟨default,trail,default⟩⟩

private theorem fresh_step {M : Machine Γ Λ} {d : Dir} {q r : Λ} (trail : ListBlank Γ)
    (h : directed M d q=some r) :
    ∃ trail', M.step (freshCfg d q trail)=some (freshCfg d r trail') := by
  unfold directed at h
  cases he : M q default with
  | none => simp [he] at h
  | some p =>
    obtain ⟨s,⟨a,b⟩⟩ := p
    by_cases hb : b=d
    · subst b
      simp only [he,Option.bind_some,ite_true] at h
      subst s
      refine ⟨trail.cons a,?_⟩
      have hhead : (default : ListBlank Γ).head = default := rfl
      have htail : (default : ListBlank Γ).tail = default := rfl
      cases d <;> simp [freshCfg,Machine.step,he,Tape.write,Tape.move,hhead,htail]
    · simp [he,hb] at h

private theorem fresh_trace {M : Machine Γ Λ} {d : Dir} {q r : Λ} {n : ℕ}
    (h : walk (directed M d) q n=some r) :
    ∃ trail : ListBlank Γ, M.multiStep (blankCfg q) n=some (freshCfg d r trail) := by
  induction n generalizing r with
  | zero =>
    have he : q=r := by simpa [walk] using h
    subst r
    exact ⟨default,by cases d <;> rfl⟩
  | succ n ih =>
    rw [walk] at h
    obtain ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨trail,ht⟩ := ih hu
    obtain ⟨trail',ht'⟩ := fresh_step trail hr
    exact ⟨trail',by rw [Machine.multiStep_succ,ht,Option.bind_some]; exact ht'⟩

/-- If the indicated directed walk lasts through the state count, the original
machine does not halt, even after an initial blank-only prefix. -/
theorem not_halting_of_directed_walk [Fintype Λ] {M : Machine Γ Λ} {j : ℕ} {q : Λ} (d : Dir)
    (hpre : M.multiStep (Machine.init []) j=some (blankCfg q))
    (h : (walk (directed M d) q (Fintype.card Λ)).isSome) : ¬ M.IsHalting := by
  intro hM
  obtain ⟨N,hN⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp
    ((Option.isSome_iff_ne_none).mp (full_walk_never_exits h (N+1)))
  obtain ⟨trail,ht⟩ := fresh_trace hr
  have hNONE := Machine.multiStep_eq_none_mono hN (show N+1 ≤ j+(N+1) by omega)
  rw [multistep_add,hpre,Option.bind_some,ht] at hNONE
  contradiction

end BlankPrefix

#print axioms BlankPrefix.full_walk_never_exits
#print axioms BlankPrefix.not_halting_of_directed_walk
