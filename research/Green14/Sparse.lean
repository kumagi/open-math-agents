import Mathlib

/-! Verifying a bounded red-site search using arithmetic progressions. -/

namespace GreenSparse

open Finset

def NoRedTriple (w : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ x y z, x < y → y < z → z < n → x+z = 2*y →
    w x = true → w y = true → w z = false

def AllProgressionsHit (w : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ a d, 0 < d → a+18*d < n → ∃ t < 19, w (a+t*d) = true

def redSites (w : ℕ → Bool) (n : ℕ) : Finset ℕ := (range n).filter (fun x => w x = true)

def Progression := ℕ × ℕ

def valid (n : ℕ) (p : Progression) : Bool := decide (0 < p.2 ∧ p.1+18*p.2 < n)

def sites (p : Progression) : List ℕ := (List.range 19).map (fun t => p.1+t*p.2)

def options (p : Progression) (blue : List ℕ) : List ℕ :=
  (sites p).filter (fun i => !blue.contains i)

theorem site_le {n : ℕ} {p : Progression} (hv : valid n p = true) {x : ℕ}
    (hx : x ∈ sites p) : x < n := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  have hlt := List.mem_range.mp ht
  have hmul := Nat.mul_le_mul_right p.2 (show t ≤ 18 by omega)
  have hbound := (of_decide_eq_true hv).2
  omega

theorem option_not_blue {p : Progression} {blue : List ℕ} {x : ℕ}
    (hx : x ∈ options p blue) : x ∉ blue := by
  simpa using (List.mem_filter.mp hx).2

theorem option_site {p : Progression} {blue : List ℕ} {x : ℕ}
    (hx : x ∈ options p blue) : x ∈ sites p := (List.mem_filter.mp hx).1

def RedKnown (w : ℕ → Bool) (n : ℕ) (red : List ℕ) : Prop :=
  red.Nodup ∧ ∀ x ∈ red, x < n ∧ w x = true

def BlueKnown (w : ℕ → Bool) (n : ℕ) (blue : List ℕ) : Prop :=
  ∀ x ∈ blue, x < n → w x = false

theorem option_hit {w : ℕ → Bool} {n : ℕ} {p : Progression} {blue : List ℕ}
    (hh : AllProgressionsHit w n) (hv : valid n p = true) (hb : BlueKnown w n blue) :
    ∃ j ∈ options p blue, j < n ∧ w j = true := by
  have h := of_decide_eq_true hv
  obtain ⟨t, ht, hw⟩ := hh p.1 p.2 h.1 h.2
  have hmem : p.1+t*p.2 ∈ sites p := List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  have hlt := site_le hv hmem
  have hnb : p.1+t*p.2 ∉ blue := by
    intro hz
    have hcontra := hb _ hz hlt
    rw [hw] at hcontra
    contradiction
  exact ⟨_, List.mem_filter.mpr ⟨hmem, by simpa using hnb⟩, hlt, hw⟩

/-- Any completion of two distinct red sites to a three-term progression is blue. -/
def forcedPair (x y : ℕ) : List ℕ :=
  (if y ≤ 2*x then [2*x-y] else []) ++
  (if x ≤ 2*y then [2*y-x] else []) ++
  (if (x+y)%2 = 0 then [(x+y)/2] else [])

theorem forcedPair_blue {w : ℕ → Bool} {n x y z : ℕ} (h : NoRedTriple w n)
    (hx : x < n) (hy : y < n) (hne : x ≠ y) (hrx : w x = true) (hry : w y = true)
    (hz : z ∈ forcedPair x y) (hzn : z < n) : w z = false := by
  by_contra! hzred
  have hzred : w z = true := by simpa using hzred
  have bad {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < n) (he : a+c = 2*b)
      (ha : w a = true) (hb : w b = true) (hcr : w c = true) : False := by
    simpa [hcr] using h a b c hab hbc hc he ha hb
  simp only [forcedPair, List.mem_append] at hz
  rcases hz with (hL | hR) | hM
  · split at hL <;> rename_i hc
    · have hz' : z = 2*x-y := by simpa using hL
      by_cases hxy : x < y
      · exact bad (a := z) (b := x) (c := y) (by omega) (by omega) hy (by omega) hzred hrx hry
      · exact bad (a := y) (b := x) (c := z) (by omega) (by omega) hzn (by omega) hry hrx hzred
    · simp at hL
  · split at hR <;> rename_i hc
    · have hz' : z = 2*y-x := by simpa using hR
      by_cases hxy : x < y
      · exact bad (a := x) (b := y) (c := z) (by omega) (by omega) hzn (by omega) hrx hry hzred
      · exact bad (a := z) (b := y) (c := x) (by omega) (by omega) hx (by omega) hzred hry hrx
    · simp at hR
  · split at hM <;> rename_i hc
    · have hz' : z = (x+y)/2 := by simpa using hM
      by_cases hxy : x < y
      · exact bad (a := x) (b := z) (c := y) (by omega) (by omega) hy (by omega) hrx hzred hry
      · exact bad (a := y) (b := z) (c := x) (by omega) (by omega) hx (by omega) hry hzred hrx
    · simp at hM

def extendBlue (j : ℕ) (red blue excluded : List ℕ) : List ℕ :=
  (red.flatMap (forcedPair j)) ++ excluded ++ blue

theorem extendBlue_sound {w : ℕ → Bool} {n j : ℕ} {red blue excluded : List ℕ}
    (hred : NoRedTriple w n) (hr : RedKnown w n red) (hb : BlueKnown w n blue)
    (he : BlueKnown w n excluded) (hjn : j < n) (hjr : w j = true) (hjnr : j ∉ red) :
    BlueKnown w n (extendBlue j red blue excluded) := by
  intro z hz hzn
  simp only [extendBlue, List.mem_append, List.mem_flatMap] at hz
  rcases hz with (⟨x, hx, hz⟩ | hz) | hz
  · exact forcedPair_blue hred hjn (hr.2 x hx).1 (fun heq => hjnr (heq ▸ hx)) hjr (hr.2 x hx).2 hz hzn
  · exact he z hz hzn
  · exact hb z hz hzn

def packCheck (n : ℕ) (blue : List ℕ) : List ℕ → List Progression → Bool
  | _, [] => true
  | seen, p::rest =>
    (valid n p && (options p blue).all (fun j => !seen.contains j)) &&
      packCheck n blue (options p blue ++ seen) rest

theorem packCheck_sound {w : ℕ → Bool} {n : ℕ} {blue : List ℕ}
    (hh : AllProgressionsHit w n) (hb : BlueKnown w n blue)
    (pack : List Progression) (seen : List ℕ) (hc : packCheck n blue seen pack = true) :
    ∃ chosen : List ℕ, RedKnown w n chosen ∧ chosen.length = pack.length ∧
      ∀ x ∈ chosen, x ∉ seen := by
  induction pack generalizing seen with
  | nil => exact ⟨[], by simp [RedKnown]⟩
  | cons p ps ih =>
    simp only [packCheck, Bool.and_eq_true] at hc
    obtain ⟨j, hj, hjn, hjw⟩ := option_hit hh hc.1.1 hb
    have hjs : j ∉ seen := by simpa using List.all_eq_true.mp hc.1.2 j hj
    obtain ⟨rest, hrest, hlen, hdis⟩ := ih _ hc.2
    have hjnr : j ∉ rest := fun h => hdis j h (List.mem_append_left _ hj)
    refine ⟨j::rest, ⟨List.nodup_cons.mpr ⟨hjnr, hrest.1⟩, ?_⟩, by simp [hlen], ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hjn, hjw⟩
      · exact hrest.2 x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hjs
      · exact fun hz => hdis x hx (List.mem_append_right _ hz)

theorem known_length_le {w : ℕ → Bool} {n : ℕ} {r : List ℕ} (hr : RedKnown w n r) :
    r.length ≤ (redSites w n).card := by
  rw [← List.toFinset_card_of_nodup hr.1]
  apply card_le_card
  intro x hx
  obtain ⟨hxn, hxw⟩ := hr.2 x (List.mem_toFinset.mp hx)
  simpa [redSites] using And.intro hxn hxw


inductive Certificate where
  | blocked (p : Progression)
  | packed (ps : List Progression)
  | split (p : Progression) (children : List Certificate)

def checkBranches (step : ℕ → List ℕ → Certificate → Bool) :
    List ℕ → List Certificate → List ℕ → Bool
  | [], [], _ => true
  | j::js, c::cs, excluded => step j excluded c && checkBranches step js cs (j::excluded)
  | _, _, _ => false

def checkProof (n cap : ℕ) : ℕ → List ℕ → List ℕ → Certificate → Bool
  | 0, _, _, _ => false
  | _+1, _, blue, .blocked p => valid n p && (options p blue).isEmpty
  | _+1, red, blue, .packed ps =>
    decide (cap < red.length+ps.length) && packCheck n blue red ps
  | fuel+1, red, blue, .split p cs =>
    (valid n p && (sites p).all (fun j => !red.contains j)) &&
      checkBranches (fun j excluded c =>
        checkProof n cap fuel (j::red) (extendBlue j red blue excluded) c)
        (options p blue) cs []

private theorem branch_refutes {w : ℕ → Bool} {n : ℕ}
    (step : ℕ → List ℕ → Certificate → Bool)
    (choices : List ℕ) (trees : List Certificate) (excluded : List ℕ)
    (h : checkBranches step choices trees excluded = true)
    (hstep : ∀ j ∈ choices, ∀ cut c, BlueKnown w n cut → step j cut c = true →
      w j = true → False)
    (hblue : BlueKnown w n excluded) :
    ∀ j ∈ choices, w j = false := by
  induction choices generalizing trees excluded with
  | nil => simp
  | cons i is ih =>
    cases trees with
    | nil => simp [checkBranches] at h
    | cons c cs =>
      simp only [checkBranches, Bool.and_eq_true] at h
      have hi : w i = false := by
        by_contra! hi
        exact hstep i List.mem_cons_self excluded c hblue h.1 (by simpa using hi)
      have he : BlueKnown w n (i::excluded) := by
        intro j hj hjn
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hi
        · exact hblue j hj hjn
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact ih cs (i::excluded) h.2
          (fun j hj => hstep j (List.mem_cons_of_mem i hj)) he j hj

theorem checkProof_sound {w : ℕ → Bool} {n cap fuel : ℕ} {red blue : List ℕ}
    {cert : Certificate} (hred : NoRedTriple w n) (hh : AllProgressionsHit w n)
    (hr : RedKnown w n red) (hb : BlueKnown w n blue) (hcap : (redSites w n).card ≤ cap)
    (hc : checkProof n cap fuel red blue cert = true) : False := by
  induction fuel generalizing red blue cert with
  | zero => simp [checkProof] at hc
  | succ fuel ih =>
    cases cert with
    | blocked p =>
      simp only [checkProof, Bool.and_eq_true] at hc
      obtain ⟨j, hj, _, _⟩ := option_hit hh hc.1 hb
      have he := List.isEmpty_iff.mp hc.2
      simp [he] at hj
    | packed ps =>
      simp only [checkProof, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨xs, hxs, hlen, hdis⟩ := packCheck_sound hh hb ps red hc.2
      have hknown : RedKnown w n (xs++red) := by
        refine ⟨List.nodup_append'.mpr ⟨hxs.1, hr.1, ?_⟩, ?_⟩
        · exact fun x hx hy => hdis x hx hy
        · intro j hj
          exact (List.mem_append.mp hj).elim (hxs.2 j) (hr.2 j)
      have hbound := (known_length_le hknown).trans hcap
      simp only [List.length_append, hlen] at hbound
      omega
    | split p cs =>
      simp only [checkProof, Bool.and_eq_true] at hc
      obtain ⟨j, hj, _, hjr⟩ := option_hit hh hc.1.1 hb
      have hrule : ∀ i ∈ options p blue, ∀ cut c, BlueKnown w n cut →
          checkProof n cap fuel (i::red) (extendBlue i red blue cut) c = true →
          w i = true → False := by
        intro i hi cut c hcut hstep hir
        have his := option_site hi
        have hin := site_le hc.1.1 his
        have hinr : i ∉ red := by simpa using List.all_eq_true.mp hc.1.2 i his
        have hnew : RedKnown w n (i::red) := by
          refine ⟨List.nodup_cons.mpr ⟨hinr, hr.1⟩, ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨hin, hir⟩
          · exact hr.2 y hy
        exact ih hnew (extendBlue_sound hred hr hb hcut hin hir hinr) hstep
      have hblue : BlueKnown w n [] := by simp [BlueKnown]
      have hjb := branch_refutes _ _ _ _ hc.2 hrule hblue j hj
      rw [hjr] at hjb
      contradiction

theorem lower_bound_of_checked {w : ℕ → Bool} {n cap fuel : ℕ} {cert : Certificate}
    (hred : NoRedTriple w n) (hh : AllProgressionsHit w n)
    (hc : checkProof n cap fuel [] [] cert = true) : cap < (redSites w n).card := by
  by_contra! hcap
  exact checkProof_sound hred hh (by simp [RedKnown]) (by simp [BlueKnown]) hcap hc

/-- A partial coloring can have no completion within the cardinality cap. -/
def Refuted (n cap : ℕ) (red blue : List ℕ) : Prop :=
  ∀ w, NoRedTriple w n → AllProgressionsHit w n → RedKnown w n red →
    BlueKnown w n blue → (redSites w n).card ≤ cap → False

theorem refuted_of_check {n cap fuel : ℕ} {red blue : List ℕ} {cert : Certificate}
    (hc : checkProof n cap fuel red blue cert = true) : Refuted n cap red blue := by
  intro w hred hh hr hb hcap
  exact checkProof_sound hred hh hr hb hcap hc

def BranchesRefuted (n cap : ℕ) (red blue : List ℕ) : List ℕ → List ℕ → Prop
  | [], _ => True
  | j::rest, excluded => Refuted n cap (j::red) (extendBlue j red blue excluded) ∧
      BranchesRefuted n cap red blue rest (j::excluded)

theorem refuted_of_split {n cap : ℕ} {red blue : List ℕ} {p : Progression}
    (hv : valid n p = true) (hnew : (sites p).all (fun j => !red.contains j) = true)
    (hre : BranchesRefuted n cap red blue (options p blue) []) : Refuted n cap red blue := by
  intro w hred hh hr hb hcap
  have habs : ∀ choices : List ℕ, (∀ j ∈ choices, j ∈ options p blue) →
      ∀ cut : List ℕ, BlueKnown w n cut → BranchesRefuted n cap red blue choices cut →
      ∀ j ∈ choices, w j = false := by
    intro choices
    induction choices with
    | nil => simp
    | cons i is ih =>
      intro hs cut hcut hc
      obtain ⟨hhere, hrest⟩ := hc
      have hin := hs i List.mem_cons_self
      have his := option_site hin
      have hil := site_le hv his
      have hir : i ∉ red := by simpa using List.all_eq_true.mp hnew i his
      have hb' : w i = false := by
        by_contra! hi
        have hri : w i = true := by simpa using hi
        have hhred : RedKnown w n (i::red) := by
          refine ⟨List.nodup_cons.mpr ⟨hir, hr.1⟩, ?_⟩
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨hil, hri⟩
          · exact hr.2 j hj
        exact hhere w hred hh hhred (extendBlue_sound hred hr hb hcut hil hri hir) hcap
      have hc' : BlueKnown w n (i::cut) := by
        intro j hj hjn
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hb'
        · exact hcut j hj hjn
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hb'
      · exact ih (fun x hx => hs x (List.mem_cons_of_mem i hx)) (i::cut) hc' hrest j hj
  obtain ⟨j, hj, _, hjr⟩ := option_hit hh hv hb
  have hjb := habs (options p blue) (fun _ h => h) [] (by simp [BlueKnown]) hre j hj
  rw [hjr] at hjb
  contradiction

theorem lower_bound_of_refuted {w : ℕ → Bool} {n cap : ℕ} (hr : NoRedTriple w n)
    (hh : AllProgressionsHit w n) (h : Refuted n cap [] []) : cap < (redSites w n).card := by
  by_contra! hcap
  exact h _ hr hh (by simp [RedKnown]) (by simp [BlueKnown]) hcap

end GreenSparse

#print axioms GreenSparse.lower_bound_of_checked
