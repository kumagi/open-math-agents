import Five

/-! Weighted counts of the blank instruction rows at the write-zero start. -/

namespace BlankPrefix

open Turing Turing.BusyBeaver Finset

def silentCode (q : Fin 5) : Fin 7 := ⟨q.val,by omega⟩

def blankKind (entry : Option (Option (Fin 5) × Stmt (Fin 2))) : Fin 7 :=
  match entry with
  | some (some q,cmd) => if cmd.symbol=0 then silentCode q else 5
  | _ => 6

/-- Code 0 is immediate halt. Each remaining code specifies a state option, bit and direction. -/
def instruction (code : Fin 25) : Option (Option (Fin 5) × Stmt (Fin 2)) :=
  if code.val=0 then none else
    let i := code.val-1
    let q := i/4
    let r := if h : q < 5 then some ⟨q,h⟩ else none
    let a : Fin 2 := ⟨i/2%2,by omega⟩
    let d := if i%2=0 then Dir.left else Dir.right
    some (r,Stmt.write a d)

def weight (kind : Fin 7) : ℕ :=
  if kind.val < 5 then 2 else if kind.val = 5 then 10 else 5

theorem each_kind_fiber :
    ∀ kind : Fin 7, (univ.filter fun c : Fin 25 => blankKind (instruction c)=kind).card = weight kind := by
  decide +kernel

/-- The raw blank instruction classification distinguishes exactly the silent transitions. -/
theorem silent_code_iff {M : FiveMachine} {q r : Fin 5} :
    blankKind (M q 0) = silentCode r ↔ silent M q = some r := by
  have h6 : (6:Fin 7) ≠ silentCode r := by
    intro he
    have hv : 6 = r.val := congrArg Fin.val he
    omega
  have h5 : (5:Fin 7) ≠ silentCode r := by
    intro he
    have hv : 5 = r.val := congrArg Fin.val he
    omega
  change _ ↔ (M q 0).bind (fun p => if p.2.symbol=0 then p.1 else none) = _
  cases h : M q 0 with
  | none =>
    change (6:Fin 7)=silentCode r ↔ none=some r
    simp [h6]
  | some entry =>
    obtain ⟨s,⟨a,d⟩⟩ := entry
    cases s with
    | none => simp [blankKind,h6]
    | some s =>
      fin_cases a
      · change silentCode s=silentCode r ↔ some s=some r
        constructor
        · intro he
          exact congrArg some (Fin.ext (congrArg (fun x : Fin 7 => x.val) he))
        · intro he
          exact congrArg silentCode (Option.some.inj he)
      · change (5:Fin 7)=silentCode r ↔ none=some r
        simp [h5]

private def dirBit : Dir → ℕ
  | .left => 0
  | .right => 1

def instructionCode : Option (Option (Fin 5) × Stmt (Fin 2)) → Fin 25
  | none => 0
  | some (state,cmd) =>
    let q := (state.map Fin.val).getD 5
    ⟨1+4*q+2*cmd.symbol.val+dirBit cmd.dir,by
      have hq : q≤5 := by
        dsimp [q]
        cases state with
        | none => decide
        | some r =>
          change r.val≤5
          omega
      have hd : dirBit cmd.dir ≤ 1 := by cases cmd.dir <;> decide
      omega⟩

theorem instruction_bijective : Function.Bijective instruction := by
  have left : Function.LeftInverse instructionCode instruction := by decide +kernel
  have right : Function.RightInverse instructionCode instruction := by
    intro entry
    cases entry with
    | none => rfl
    | some pair =>
      obtain ⟨q,⟨bit,dir⟩⟩ := pair
      cases q with
      | none => fin_cases bit <;> cases dir <;> rfl
      | some q => fin_cases q <;> fin_cases bit <;> cases dir <;> rfl
  exact ⟨left.injective,right.surjective⟩

abbrev BlankRows := Fin 7 × Fin 7 × Fin 7 × Fin 7

def rows (table : BlankRows) (q : Fin 5) : Fin 7 :=
  match q.val with
  | 0 => 1
  | 1 => table.1
  | 2 => table.2.1
  | 3 => table.2.2.1
  | _ => table.2.2.2

/-- Class 0 is an entirely silent cycle. Classes 1–4 are first marks and 5–8 are
terminal instructions, indexed by the number of preceding silent steps. -/
def outcomeFrom (table : BlankRows) (q : Fin 5) (steps : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel+1 =>
    let next := rows table q
    if h : next.val < 5 then outcomeFrom table ⟨next.val,h⟩ (steps+1) fuel
    else if next.val = 5 then steps else steps+4

private def walkFrom (M : FiveMachine) (q : Fin 5) : ℕ → Option (Fin 5)
  | 0 => some q
  | n+1 => (silent M q).bind fun r => walkFrom M r n

private theorem walkFrom_succ (M : FiveMachine) (q : Fin 5) (n : ℕ) :
    walkFrom M q (n+1) = (walkFrom M q n).bind (silent M) := by
  induction n generalizing q with
  | zero => cases he : silent M q <;> simp [walkFrom,he]
  | succ n ih =>
    simp only [walkFrom,Option.bind_assoc]
    congr 1
    funext r
    exact ih r

private theorem none_iff_zero {M : FiveMachine} {table : BlankRows}
    (hrows : ∀ q : Fin 5, rows table q=blankKind (M q 0))
    (n : ℕ) (q : Fin 5) {steps : ℕ} (hs : 0<steps) :
    outcomeFrom table q steps n=0 ↔ (walkFrom M q n).isSome := by
  induction n generalizing q steps with
  | zero => simp [walkFrom,outcomeFrom]
  | succ n ih =>
    unfold outcomeFrom walkFrom
    by_cases he : (rows table q).val < 5
    · let r : Fin 5 := ⟨(rows table q).val,he⟩
      have hkind : blankKind (M q 0)=silentCode r := (hrows q).symm.trans (Fin.ext rfl)
      have hr := silent_code_iff.mp hkind
      rw [dif_pos he,hr,Option.bind_some]
      exact ih r (by omega)
    · have hnone : silent M q=none := by
        by_contra! hno
        obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp hno
        have hval : (rows table q).val=r.val :=
          congrArg Fin.val ((hrows q).trans (silent_code_iff.mpr hr))
        omega
      rw [dif_neg he,hnone]
      by_cases hmark : (rows table q).val=5 <;> simp [hmark,hs.ne']

/-- The cyclic outcome of the table is a nonhalting certificate for every completion. -/
theorem table_cycle_nonhalting {M : FiveMachine} {table : BlankRows}
    (h0 : M 0 0=some (some 1,Stmt.write 0 Dir.right))
    (hrows : ∀ q : Fin 5, rows table q=blankKind (M q 0))
    (hcycle : outcomeFrom table 1 1 4=0) : ¬ M.IsHalting := by
  have hwalk : ∀ n, prefixState M (n+1)=walkFrom M 1 n := by
    intro n
    induction n with
    | zero =>
      simp [prefixState,silent,walkFrom,show (default : Fin 2)=0 from rfl,
        show (default : Fin 5)=0 from rfl,h0]
    | succ n ih =>
      rw [prefixState,ih,walkFrom_succ]
  apply not_halting_of_full_blank_walk
  change (prefixState M (4+1)).isSome
  rw [hwalk]
  exact (none_iff_zero hrows 4 1 (steps:=1) (by decide)).mp hcycle

def count (outcome : ℕ) : ℕ :=
  ∑ table : BlankRows, if outcomeFrom table 1 1 4=outcome then
    weight table.1 * weight table.2.1 * weight table.2.2.1 * weight table.2.2.2
  else 0

abbrev EncodedRows := Fin 25 × Fin 25 × Fin 25 × Fin 25

def summarize (raw : EncodedRows) : BlankRows :=
  (blankKind (instruction raw.1),blankKind (instruction raw.2.1),
    blankKind (instruction raw.2.2.1),blankKind (instruction raw.2.2.2))

private theorem row_fiber (table : BlankRows) :
    (univ.filter fun raw : EncodedRows => summarize raw=table).card =
      weight table.1 * weight table.2.1 * weight table.2.2.1 * weight table.2.2.2 := by
  rcases table with ⟨a,b,c,d⟩
  let f (i : Fin 7) : Finset (Fin 25) := univ.filter fun e => blankKind (instruction e)=i
  have he : (univ.filter fun raw : EncodedRows => summarize raw=(a,b,c,d)) =
      f a ×ˢ (f b ×ˢ (f c ×ˢ f d)) := by
    ext value
    rcases value with ⟨r,s,t,u⟩
    simp only [mem_filter,mem_univ,true_and,mem_product,f,summarize,Prod.mk.injEq]
  rw [he,card_product,card_product,card_product]
  have hf (i : Fin 7) : (f i).card = weight i := each_kind_fiber i
  simp only [hf]
  ring

/-- The weighted computation gives the unweighted count of all four free instruction codes. -/
theorem count_eq_encodings (o : ℕ) :
    count o =
      (univ.filter fun raw : EncodedRows => outcomeFrom (summarize raw) 1 1 4=o).card := by
  let s := univ.filter fun raw : EncodedRows => outcomeFrom (summarize raw) 1 1 4=o
  change count o = s.card
  rw [card_eq_sum_card_fiberwise (f := summarize) (t := univ) (fun _ _ => mem_univ _)]
  unfold count
  apply sum_congr rfl
  intro table _
  by_cases he : outcomeFrom table 1 1 4=o
  · rw [if_pos he,← row_fiber table]
    congr 1
    ext raw
    simp only [s,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨by rwa [h],h⟩
    · exact And.right
  · rw [if_neg he]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro raw h
    have hc := mem_filter.mp h
    have hm := (mem_filter.mp hc.1).2
    rw [hc.2] at hm
    exact he hm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem five_blank_table_counts :
    count 0 = 90280 ∧ count 1 = 156250 ∧ count 2 = 37500 ∧
    count 3 = 6000 ∧ count 4 = 480 ∧ count 5 = 78125 ∧
    count 6 = 18750 ∧ count 7 = 3000 ∧ count 8 = 240 := by
  decide +kernel

abbrev MarkedRows := Fin 5 → Fin 25

def complete (raw : EncodedRows) (marked : MarkedRows) : FiveMachine :=
  fun q a => if a=0 then
    match q.val with
    | 0 => some (some 1,Stmt.write 0 Dir.right)
    | 1 => instruction raw.1
    | 2 => instruction raw.2.1
    | 3 => instruction raw.2.2.1
    | _ => instruction raw.2.2.2
  else instruction (marked q)

theorem complete_injective : Function.Injective
    (fun pair : EncodedRows × MarkedRows => complete pair.1 pair.2) := by
  rintro ⟨raw,marked⟩ ⟨raw',marked'⟩ he
  have h (q : Fin 5) (a : Fin 2) : complete raw marked q a=complete raw' marked' q a :=
    congrArg (fun M : FiveMachine => M q a) he
  apply Prod.ext
  · exact Prod.ext (instruction_bijective.1 (h 1 0))
      (Prod.ext (instruction_bijective.1 (h 2 0))
        (Prod.ext (instruction_bijective.1 (h 3 0)) (instruction_bijective.1 (h 4 0))))
  · funext q
    exact instruction_bijective.1 (h q 1)

theorem complete_covers (M : FiveMachine)
    (h0 : M 0 0=some (some 1,Stmt.write 0 Dir.right)) :
    ∃ raw marked, complete raw marked=M := by
  have h (q : Fin 5) (a : Fin 2) := instruction_bijective.2 (M q a)
  choose code hcode using h
  refine ⟨(code 1 0,code 2 0,code 3 0,code 4 0),(fun q => code q 1),?_⟩
  funext q a
  fin_cases a
  · fin_cases q <;> simp [complete,h0,hcode]
  · simpa [complete] using hcode q 1

theorem cyclic_completion {raw : EncodedRows} (marked : MarkedRows)
    (h : outcomeFrom (summarize raw) 1 1 4=0) : ¬ (complete raw marked).IsHalting :=
  table_cycle_nonhalting rfl (fun q => by fin_cases q <;> rfl) h

theorem count_cyclic_completions :
    count 0 * (25^5 : ℕ) = 881640625000 := by
  rw [five_blank_table_counts.1]
  norm_num

end BlankPrefix

#print axioms BlankPrefix.each_kind_fiber
#print axioms BlankPrefix.silent_code_iff
#print axioms BlankPrefix.five_blank_table_counts
#print axioms BlankPrefix.count_eq_encodings
#print axioms BlankPrefix.instruction_bijective
#print axioms BlankPrefix.table_cycle_nonhalting
#print axioms BlankPrefix.complete_injective
#print axioms BlankPrefix.cyclic_completion
#print axioms BlankPrefix.count_cyclic_completions
#print axioms BlankPrefix.complete_covers
