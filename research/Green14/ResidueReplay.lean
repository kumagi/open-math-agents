import SparseFast

/-! A numerical replay of residue-mask refutations. -/

namespace GreenSparse.Residues

structure State where
  red : List ℕ
  blue : ℕ
  deriving DecidableEq

def Compatible (w : ℕ → Bool) (n : ℕ) (state : State) : Prop :=
  RedKnown w n state.red ∧ ∀ i < n, state.blue.testBit i = true → w i = false

def addRed (state : State) (j : ℕ) : State :=
  ⟨j::state.red, bits (state.red.flatMap (forcedPair j)) ||| state.blue⟩

def addBlue (state : State) (j : ℕ) : State := ⟨state.red, 2^j ||| state.blue⟩

theorem paint_red {w : ℕ → Bool} {n j : ℕ} {s : State}
    (hred : NoRedTriple w n) (hs : Compatible w n s)
    (hjn : j < n) (hj : w j = true) (hnew : j ∉ s.red) :
    Compatible w n (addRed s j) := by
  refine ⟨⟨List.nodup_cons.mpr ⟨hnew, hs.1.1⟩, ?_⟩, ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hjn, hj⟩
    · exact hs.1.2 i hi
  · intro i hin hbits
    simp only [addRed, Nat.testBit_lor, Bool.or_eq_true, bit_mem_iff, List.mem_flatMap] at hbits
    rcases hbits with ⟨k,hk,hi⟩ | hi
    · obtain ⟨hkn,hkr⟩ := hs.1.2 k hk
      exact forcedPair_blue hred hjn hkn (fun h => hnew (h ▸ hk)) hj hkr hi hin
    · exact hs.2 i hin hi

theorem paint_blue {w : ℕ → Bool} {n j : ℕ} {s : State}
    (hs : Compatible w n s) (hj : w j = false) : Compatible w n (addBlue s j) := by
  refine ⟨hs.1, ?_⟩
  intro i hin hbits
  simp only [addBlue, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hbits
  rcases hbits with rfl | hbit
  · exact hj
  · exact hs.2 i hin hbit

def move (n code : ℕ) (state : State) : Option (List State) :=
  if code < n then
    if ((bits state.red ||| state.blue).testBit code) then none
    else some [addRed state code, addBlue state code]
  else
    let ap : Progression := (code%n, code/n)
    let mask := bits (sites ap)
    if valid n ap && ((mask &&& bits state.red) == 0) then
      let candidates := subtractMask mask state.blue
      if candidates == 0 then some []
      else
        let j := candidates.log2
        if candidates == 2^j then some [addRed state j] else none
    else none

theorem move_preserves {w : ℕ → Bool} {n code : ℕ} {s : State} {next : List State}
    (hr : NoRedTriple w n) (hh : AllProgressionsHit w n) (hs : Compatible w n s)
    (hm : move n code s = some next) : ∃ t ∈ next, Compatible w n t := by
  unfold move at hm
  split at hm <;> rename_i hpart
  · split at hm <;> rename_i hsplit
    · contradiction
    · injection hm with he
      subst next
      by_cases hyes : w code = true
      · have hnew : code ∉ s.red := by
          intro h
          simp [(bit_mem_iff s.red code).mpr h] at hsplit
        exact ⟨_, by simp, paint_red hr hs hpart hyes hnew⟩
      · have hno : w code = false := by simpa using hyes
        exact ⟨_, by simp, paint_blue hs hno⟩
  · dsimp only at hm
    let p : Progression := (code%n, code/n)
    let m := bits (sites p)
    let candidates := subtractMask m s.blue
    change (if valid n p && (m &&& bits s.red == 0) then
        if candidates == 0 then some [] else if candidates == 2^candidates.log2 then
          some [addRed s candidates.log2] else none else none) = some next at hm
    split at hm <;> rename_i hvert
    · simp only [Bool.and_eq_true] at hvert
      obtain ⟨hv,hdis⟩ := hvert
      have hdis' := beq_iff_eq.mp hdis
      have hpars := of_decide_eq_true hv
      obtain ⟨t, ht, hred⟩ := hh p.1 p.2 hpars.1 hpars.2
      let i := p.1+t*p.2
      have his : i ∈ sites p := List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
      have hin := site_le hv his
      have hinc := (bit_mem_iff (sites p) i).mpr his
      have hblue : s.blue.testBit i = false := by
        by_contra! h
        have hc := hs.2 i hin (by simpa using h)
        rw [hred] at hc
        contradiction
      have hchoice : candidates.testBit i = true := by
        simp [candidates, m, bit_subtractMask, hblue, hinc]
      split at hm <;> rename_i hzero
      · rw [beq_iff_eq.mp hzero] at hchoice
        simp at hchoice
      · split at hm <;> rename_i hone
        · injection hm with he
          subst next
          have hsel : candidates.log2 = i := by
            conv_lhs at hchoice => rw [beq_iff_eq.mp hone]
            simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using hchoice
          have hnew : i ∉ s.red := by
            intro H
            have heq := congrArg (fun x : ℕ => x.testBit i) hdis'
            simp [m, hinc, (bit_mem_iff s.red i).mpr H] at heq
          refine ⟨addRed s candidates.log2, by simp, ?_⟩
          rw [hsel]
          exact paint_red hr hs hin hred hnew
        · contradiction
    · contradiction

def advance (n code : ℕ) (states : List State) : Option (List State) :=
  match states with
  | [] => none
  | s::rest => (move n code s).map (· ++ rest)

def Possibility (w : ℕ → Bool) (n : ℕ) (states : List State) : Prop :=
  ∃ state ∈ states, Compatible w n state

theorem advance_preserves {w : ℕ → Bool} {n code : ℕ} {old new : List State}
    (hr : NoRedTriple w n) (hh : AllProgressionsHit w n)
    (hv : advance n code old = some new) (hw : Possibility w n old) :
    Possibility w n new := by
  cases old with
  | nil => simp [Possibility] at hw
  | cons state old =>
    simp only [advance] at hv
    cases hm : move n code state with
    | none => simp [hm] at hv
    | some fresh =>
      simp only [hm, Option.map_some, Option.some.injEq] at hv
      subst new
      obtain ⟨x, hx, hw⟩ := hw
      obtain rfl | hx := List.mem_cons.mp hx
      · obtain ⟨y, hy, hw'⟩ := move_preserves hr hh hw hm
        exact ⟨y, List.mem_append_left _ hy, hw'⟩
      · exact ⟨x, List.mem_append_right _ hx, hw⟩

/-- Read at most fuel many 16-bit actions, preserving the frontier of live branches. -/
def replay (n : ℕ) : ℕ → ℕ → List State → Option (List State)
  | 0, _, xs => some xs
  | fuel+1, data, xs => (advance n (data%65536) xs).bind (replay n fuel (data/65536))

def Preserves (n : ℕ) (old new : List State) : Prop :=
  ∀ w, NoRedTriple w n → AllProgressionsHit w n → Possibility w n old → Possibility w n new

theorem Preserves.trans {n : ℕ} {a b c : List State} (h1 : Preserves n a b)
    (h2 : Preserves n b c) : Preserves n a c := fun w hred hh h => h2 w hred hh (h1 w hred hh h)

theorem preserves_of_replay {n fuel data : ℕ} {old new : List State}
    (h : replay n fuel data old = some new) : Preserves n old new := by
  intro w hr hh hw
  induction fuel generalizing data old new with
  | zero =>
    simp [replay] at h
    rwa [h] at hw
  | succ k ih =>
    simp only [replay] at h
    cases hk : advance n (data%65536) old with
    | none => simp [hk] at h
    | some mid =>
      simp only [hk, Option.bind_some] at h
      exact ih h (advance_preserves hr hh hk hw)

end GreenSparse.Residues

#print axioms GreenSparse.Residues.preserves_of_replay
