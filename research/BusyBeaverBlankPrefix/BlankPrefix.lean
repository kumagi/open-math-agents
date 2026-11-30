import FormalConjectures.Wikipedia.BusyBeaver
import Mathlib.Data.Fintype.Pigeonhole

/-! The part of a halting Turing computation before the first nonblank write. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver

variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]

def blankCfg (q : Λ) : Cfg Γ Λ := ⟨some q,Tape.mk₁ []⟩

/-- The finite graph of transitions that leave an empty tape empty and keep running. -/
def silent [DecidableEq Γ] (M : Machine Γ Λ) (q : Λ) : Option Λ :=
  (M q default).bind fun p => if p.2.symbol = default then p.1 else none

/-- The state walk before the first transition that writes a mark or halts. -/
def prefixState [DecidableEq Γ] (M : Machine Γ Λ) : ℕ → Option Λ
  | 0 => some default
  | n+1 => (prefixState M n).bind (silent M)

private theorem blank_preserved (d : Dir) :
    ((Tape.mk₁ ([] : List Γ)).write default).move d = Tape.mk₁ [] := by
  have hc : (ListBlank.mk ([] : List Γ)).cons default = ListBlank.mk [] := by
    rw [ListBlank.cons_mk]
    exact Quotient.sound' (Or.inr ⟨1,rfl⟩)
  cases d
  · change (⟨default,ListBlank.mk [],(ListBlank.mk []).cons default⟩ : Tape Γ) =
      ⟨default,ListBlank.mk [],ListBlank.mk []⟩
    rw [hc]
  · change (⟨default,(ListBlank.mk []).cons default,ListBlank.mk []⟩ : Tape Γ) =
      ⟨default,ListBlank.mk [],ListBlank.mk []⟩
    rw [hc]

private theorem step_silent [DecidableEq Γ] {M : Machine Γ Λ} {q r : Λ}
    (h : silent M q = some r) : M.step (blankCfg q) = some (blankCfg r) := by
  unfold silent at h
  cases he : M q default with
  | none => simp [he] at h
  | some p =>
    obtain ⟨u,⟨a,d⟩⟩ := p
    rw [he] at h
    by_cases ha : a=default
    · subst a
      simp only [Option.bind_some,ite_true] at h
      subst u
      change (M q default).map (fun ⟨q',cmd⟩ =>
        ⟨q',((Tape.mk₁ ([] : List Γ)).write cmd.symbol).move cmd.dir⟩) = some (blankCfg r)
      rw [he]
      simp [blankCfg, blank_preserved]
    · simp [ha] at h

theorem multistep_of_prefixState [DecidableEq Γ] {M : Machine Γ Λ} {n : ℕ} {q : Λ}
    (h : prefixState M n = some q) :
    M.multiStep (Machine.init []) n = some (blankCfg q) := by
  induction n generalizing q with
  | zero =>
    have hq : (default : Λ) = q := by simpa [prefixState] using h
    subst q
    rfl
  | succ n ih =>
    rw [prefixState] at h
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h
    rw [Machine.multiStep_succ,ih hr,Option.bind_some]
    exact step_silent hs

private theorem prefix_none_mono [DecidableEq Γ] {M : Machine Γ Λ} {i j : ℕ}
    (he : prefixState M i = none) (hij : i≤j) : prefixState M j = none := by
  induction j,hij using Nat.le_induction with
  | base => exact he
  | succ j hj ih => simp [prefixState,ih]

theorem multistep_add (M : Machine Γ Λ) (cfg : Cfg Γ Λ) (a b : ℕ) :
    M.multiStep cfg (a+b) = (M.multiStep cfg a).bind (fun c => M.multiStep c b) := by
  induction b with
  | zero =>
    cases M.multiStep cfg a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc,Machine.multiStep_succ,ih]
    cases M.multiStep cfg a with
    | none => rfl
    | some s => simp only [Option.bind_some,Machine.multiStep_succ]

private theorem not_halting_of_repeat {M : Machine Γ Λ} {i j : ℕ} {s : Cfg Γ Λ}
    (hij : i<j) (hi : M.multiStep (Machine.init []) i = some s)
    (hj : M.multiStep (Machine.init []) j = some s) : ¬ M.IsHalting := by
  intro h
  obtain ⟨N,hN⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp h
  let period := j-i
  have hpos : 0<period := by dsimp [period]; omega
  have hc : M.multiStep s period = some s := by
    rw [show j=i+period by dsimp [period]; omega,multistep_add,hi,Option.bind_some] at hj
    exact hj
  have hs (k : ℕ) : M.multiStep (Machine.init []) (i+k*period) = some s := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,multistep_add,ih,Option.bind_some,hc]
  have hle : N+1 ≤ i+(N+1)*period :=
    (Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_left _ _)
  have hnone := Machine.multiStep_eq_none_mono hN hle
  rw [hs] at hnone
  contradiction

/-- A still-running walk of length equal to the state count certifies nonhalting. -/
theorem not_halting_of_full_blank_walk [DecidableEq Γ] [Fintype Λ]
    {M : Machine Γ Λ} (h : (prefixState M (Fintype.card Λ)).isSome) : ¬ M.IsHalting := by
  have hall (i : Fin (Fintype.card Λ+1)) : (prefixState M i.val).isSome := by
    rw [Option.isSome_iff_ne_none]
    intro hi
    have hn := prefix_none_mono hi (show i.val≤Fintype.card Λ by omega)
    simp [hn] at h
  let f (i : Fin (Fintype.card Λ+1)) : Λ := (prefixState M i.val).get (hall i)
  have hval (i : Fin (Fintype.card Λ+1)) : prefixState M i.val = some (f i) := by
    exact (Option.some_get (hall i)).symm
  obtain ⟨i,j,hne,hs⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hlt : i.val < j.val ∨ j.val < i.val := by
    have hnv : i.val ≠ j.val := fun he => hne (Fin.ext he)
    omega
  have hi := multistep_of_prefixState (hval i)
  have hj := multistep_of_prefixState (hval j)
  rw [hs] at hi
  rcases hlt with hlt | hlt
  · exact not_halting_of_repeat hlt hi hj
  · exact not_halting_of_repeat hlt hj hi

/-- A halting machine stops walking on the blank tape before repeating a state. -/
theorem exists_first_exit [DecidableEq Γ] [Fintype Λ] {M : Machine Γ Λ} (h : M.IsHalting) :
    ∃ n < Fintype.card Λ, ∃ q, prefixState M n = some q ∧ silent M q = none ∧
      M.multiStep (Machine.init []) n = some (blankCfg q) := by
  classical
  have hx : prefixState M (Fintype.card Λ) = none := by
    by_contra! hne
    exact not_halting_of_full_blank_walk (Option.isSome_iff_ne_none.mpr hne) h
  have hex : ∃ k, prefixState M k = none := ⟨_,hx⟩
  let k := Nat.find hex
  have hk : prefixState M k = none := Nat.find_spec hex
  have hcard : k≤Fintype.card Λ := Nat.find_min' hex hx
  have hk0 : 0<k := by
    by_contra! hzero
    have he : k=0 := by omega
    rw [he,prefixState] at hk
    contradiction
  have hprev : prefixState M (k-1) ≠ none :=
    Nat.find_min hex (by omega : k-1<k)
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp hprev
  have hq' : silent M q = none := by
    rw [show k=k-1+1 by omega,prefixState,hq,Option.bind_some] at hk
    exact hk
  exact ⟨k-1,by omega,q,hq,hq',multistep_of_prefixState hq⟩

end BlankPrefix

#print axioms BlankPrefix.not_halting_of_full_blank_walk
#print axioms BlankPrefix.exists_first_exit
