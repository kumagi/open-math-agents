import PalCNF

/-! Reflection and the CNF for avoiding words with at most one asymmetric pair. -/

namespace GreenSparse

open Std.Sat

def reflected (n : ℕ) (w : ℕ → Bool) (i : ℕ) : Bool := w (n-1-i)

def AtMostOneDefect (n : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ i j, i < n/2 → j < n/2 → i ≠ j →
    w i ≠ reflected n w i → w j = reflected n w j

def Oriented (n : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ i < n/2, w i = true → reflected n w i = true

theorem reflected_no_red {w n} (h : NoRedTriple w n) : NoRedTriple (reflected n w) n := by
  intro x y z hxy hyz hz he hx hy
  by_contra hn
  have hzred : reflected n w z = true := Bool.eq_true_of_not_eq_false hn
  have hb := h (n-1-z) (n-1-y) (n-1-x)
    (by omega) (by omega) (by omega) (by omega) hzred hy
  exact Bool.false_ne_true (hb.symm.trans hx)

theorem reflected_hits {w n} (h : AllProgressionsHit w n) :
    AllProgressionsHit (reflected n w) n := by
  intro a d hd ha
  let b := n-1-(a+18*d)
  have hb : b+18*d < n := by dsimp [b]; omega
  obtain ⟨t,ht,hw⟩ := h b d hd hb
  refine ⟨18-t, by omega, ?_⟩
  change w (n-1-(a+(18-t)*d)) = true
  have he : n-1-(a+(18-t)*d) = b+t*d := by
    rw [Nat.sub_mul]
    have ht' := Nat.mul_le_mul_right d (show t ≤ 18 by omega)
    dsimp [b]
    omega
  rwa [he]

private theorem refl_refl {n i : ℕ} (hi : i < n) (w : ℕ → Bool) :
    reflected n (reflected n w) i = w i := by
  unfold reflected
  congr 1
  omega

private theorem oriented_or_reflected {n w} (h : AtMostOneDefect n w) :
    Oriented n w ∨ Oriented n (reflected n w) := by
  by_cases ho : Oriented n w
  · exact Or.inl ho
  · right
    obtain ⟨a,ha,hred,hblue⟩ : ∃ a < n/2, w a = true ∧ reflected n w a = false := by
      simp only [Oriented] at ho
      push Not at ho
      obtain ⟨a,ha,ha0,ha1⟩ := ho
      exact ⟨a,ha,ha0,Bool.eq_false_of_not_eq_true ha1⟩
    have hdiff : w a ≠ reflected n w a := by simp [hred,hblue]
    intro i hi hir
    rw [refl_refl (by omega : i < n)]
    by_cases he : i = a
    · exact he.symm ▸ hred
    · exact (h a i ha hi (fun e => he e.symm) hdiff).trans hir

private theorem reflected_atMostOne {n w} (h : AtMostOneDefect n w) :
    AtMostOneDefect n (reflected n w) := by
  intro i j hi hj hne hd
  rw [refl_refl (by omega : i < n)] at hd
  rw [refl_refl (by omega : j < n)]
  exact (h i j hi hj hne (Ne.symm hd)).symm

def ordinaryLiterals (length : ℕ) (want : Bool) (p : ℕ × ℕ) : CNF.Clause ℕ :=
  (List.range length).map fun t => (p.1+t*p.2,want)

def pairLiterals (n i : ℕ) : List (CNF.Clause ℕ) :=
  let j := n-1-i
  let flag := n+i
  [[(i,false),(j,true)],
   [(i,false),(j,false),(flag,false)],
   [(i,true),(j,true),(flag,false)],
   [(i,false),(j,true),(flag,true)],
   [(i,true),(j,false),(flag,true)]]

def capLiterals (n : ℕ) : List (CNF.Clause ℕ) :=
  (List.range (n/2)).flatMap fun i =>
    ((List.range (n/2)).filter fun j => decide (i<j)).map
      fun j => [(n+i,false),(n+j,false)]

def nearCNF (n : ℕ) : CNF ℕ :=
  ⟨(((progressionRows n 3).map (ordinaryLiterals 3 false) ++
    (progressionRows n 19).map (ordinaryLiterals 19 true)) ++
    ((List.range (n/2)).flatMap (pairLiterals n) ++ capLiterals n)).toArray⟩

def nearAssignment (n : ℕ) (w : ℕ → Bool) (i : ℕ) : Bool :=
  if i<n then w i else w (i-n) != reflected n w (i-n)

private theorem read_flag (n : ℕ) (w : ℕ → Bool) (i : ℕ) :
    nearAssignment n w (n+i) = (w i != reflected n w i) := by
  simp [nearAssignment, Nat.not_lt.mpr (Nat.le_add_right n i)]

private theorem oriented_satisfies {n w} (hr : NoRedTriple w n) (hb : AllProgressionsHit w n)
    (ho : Oriented n w) (hd : AtMostOneDefect n w) : (nearCNF n).Sat (nearAssignment n w) := by
  let v := nearAssignment n w
  have read (i : ℕ) (hi : i<n) : v i = w i := by simp [v, nearAssignment, hi]
  change CNF.eval v (nearCNF n)=true
  simp only [nearCNF, CNF.eval, List.all_toArray, List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨⟨a,d⟩, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hd', hfit⟩ := (mem_progressionRows (by decide)).mp hp
    simp only [CNF.Clause.eval, ordinaryLiterals, List.any_map]
    apply List.any_eq_true.mpr
    by_cases h0 : w a = true
    · by_cases h1 : w (a+d) = true
      · refine ⟨2, by decide, beq_iff_eq.mpr ?_⟩
        rw [read _ hfit]
        exact hr a (a+d) (a+2*d) (by omega) (by omega) hfit (by omega) h0 h1
      · refine ⟨1, by decide, beq_iff_eq.mpr ?_⟩
        simpa only [Nat.one_mul, read _ (by omega : a+d<n)] using Bool.eq_false_of_not_eq_true h1
    · refine ⟨0, by decide, beq_iff_eq.mpr ?_⟩
      simpa only [Nat.zero_mul, Nat.add_zero, read a (by omega : a<n)]
        using Bool.eq_false_of_not_eq_true h0
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨⟨a,d⟩, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hd',hfit⟩ := (mem_progressionRows (by decide)).mp hp
    obtain ⟨t,ht,hw⟩ := hb a d hd' hfit
    have hlt : a+t*d<n := by
      have hm := Nat.mul_le_mul_right d (show t≤18 by omega)
      omega
    simp only [CNF.Clause.eval, ordinaryLiterals, List.any_map]
    exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr ((read _ hlt).trans hw)⟩
  · simp only [List.all_flatMap, List.all_eq_true]
    intro i hi c hc
    have hilt := List.mem_range.mp hi
    have hi0 : i<n := by omega
    have hi1 : n-1-i<n := by omega
    have ho' := ho i hilt
    have hflag : v (n+i) = (w i != w (n-1-i)) := read_flag n w i
    simp only [pairLiterals, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      cases h0 : w i <;> cases h1 : w (n-1-i) <;>
      simp [CNF.Clause.eval, read i hi0, read _ hi1, hflag, h0, h1, reflected] at ⊢ ho'
  · apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have hilt := List.mem_range.mp hi
    have hjlt := List.mem_range.mp (List.mem_filter.mp hj).1
    have hij : i<j := of_decide_eq_true (List.mem_filter.mp hj).2
    by_cases h : w i = reflected n w i
    · simp [CNF.Clause.eval, v, read_flag, h]
    · have h' := hd i j hilt hjlt hij.ne h
      simp [CNF.Clause.eval, v, read_flag, h']

/-- An avoiding word with at most one defect can be oriented, so it satisfies nearCNF. -/
theorem nearCNF_sound {n w} (hr : NoRedTriple w n) (hb : AllProgressionsHit w n)
    (hd : AtMostOneDefect n w) : ∃ v, (nearCNF n).Sat v := by
  rcases oriented_or_reflected hd with ho | ho
  · exact ⟨_, oriented_satisfies hr hb ho hd⟩
  · exact ⟨_, oriented_satisfies (reflected_no_red hr) (reflected_hits hb) ho
      (reflected_atMostOne hd)⟩

end GreenSparse

#print axioms GreenSparse.nearCNF_sound
