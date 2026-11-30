import Intervals

/-! Reflection orbits for palindromic mixed arithmetic-progression colorings. -/

namespace GreenSparse

def Palindromic (n : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ i < n, w i = w (n-1-i)

def PalGood (n : ℕ) : Prop :=
  ∃ w, Palindromic n w ∧ NoRedTriple w n ∧ AllProgressionsHit w n

def orbit (n i : ℕ) : ℕ := min i (n-1-i)

def fromOrbits (n : ℕ) (v : ℕ → Bool) (i : ℕ) : Bool := v (orbit n i)

theorem fromOrbits_pal (n : ℕ) (v : ℕ → Bool) : Palindromic n (fromOrbits n v) := by
  intro i hi
  unfold fromOrbits orbit
  rw [show n-1-(n-1-i)=i by omega, min_comm]

theorem orbit_read {n : ℕ} {w : ℕ → Bool} (h : Palindromic n w) {i : ℕ} (hi : i < n) :
    fromOrbits n w i = w i := by
  by_cases ht : i ≤ n-1-i
  · simp [fromOrbits, orbit, min_eq_left ht]
  · rw [fromOrbits, orbit, min_eq_right (by omega)]
    exact (h i hi).symm

/-- Delete equal-length prefixes and suffixes, leaving a reflection-invariant coloring. -/
theorem pal_slice {n d : ℕ} (h : PalGood (n+2*d)) : PalGood n := by
  obtain ⟨w,hm,hr,hb⟩ := h
  refine ⟨fun i => w (d+i), ?_, shifted_no_red hr (by omega), shifted_hits hb (by omega)⟩
  intro i hi
  have he := hm (d+i) (by omega)
  simpa only [show n+2*d-1-(d+i) = d+(n-1-i) by omega] using he

def progressionRows (n length : ℕ) : List (ℕ × ℕ) :=
  (List.range ((n-1)/(length-1))).flatMap fun i =>
    (List.range (n-(length-1)*(i+1))).map fun a => (a,i+1)

theorem mem_progressionRows {n k a d : ℕ} (hk : 1 < k) :
    (a,d) ∈ progressionRows n k ↔ 0 < d ∧ a+(k-1)*d<n := by
  rw [progressionRows, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨a',ha,he⟩ := List.mem_map.mp h
    have hia := List.mem_range.mp hi
    have ha' := List.mem_range.mp ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    omega
  · rintro ⟨hd,hrow⟩
    have hbound : d ≤ (n-1)/(k-1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      rw [Nat.mul_comm]
      omega
    refine ⟨d-1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨a,?_,?_⟩⟩
    · apply List.mem_range.mpr
      rw [show d-1+1=d by omega]
      omega
    · rw [show d-1+1=d by omega]

def orbitClause (n length : ℕ) (want : Bool) (v : ℕ → Bool) (p : Progression) : Bool :=
  (List.range length).any fun t => fromOrbits n v (p.1+t*p.2) == want

def orbitFormula (n : ℕ) (v : ℕ → Bool) : Bool :=
  (progressionRows n 3).all (orbitClause n 3 false v) &&
    (progressionRows n 19).all (orbitClause n 19 true v)

theorem satisfies_orbitFormula {n v} :
    orbitFormula n v = true ↔ NoRedTriple (fromOrbits n v) n ∧ AllProgressionsHit (fromOrbits n v) n := by
  unfold orbitFormula
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hred,hblue⟩
    constructor
    · intro x y z hxy hyz hz hsum hx hy
      let d := y-x
      have hrow : (x,d) ∈ progressionRows n 3 :=
        (mem_progressionRows (by decide)).mpr ⟨by dsimp [d]; omega, by dsimp [d]; omega⟩
      obtain ⟨t,ht,hval⟩ := List.any_eq_true.mp (List.all_eq_true.mp hred (x,d) hrow)
      have hlt := List.mem_range.mp ht
      have hval' : fromOrbits n v (x+t*d) = false := beq_iff_eq.mp hval
      interval_cases t
      · simp [hx] at hval'
      · rw [show x+1*d=y by dsimp [d]; omega] at hval'
        rw [hy] at hval'
        contradiction
      · rw [show x+2*d=z by dsimp [d]; omega] at hval'
        exact hval'
    · intro a d hd h
      have hrow : (a,d) ∈ progressionRows n 19 :=
        (mem_progressionRows (by decide)).mpr ⟨hd,h⟩
      obtain ⟨t,ht,hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hblue (a,d) hrow)
      exact ⟨t, List.mem_range.mp ht, beq_iff_eq.mp hv⟩
  · rintro ⟨hred,hblue⟩
    constructor
    · apply List.all_eq_true.mpr
      rintro ⟨a,d⟩ hrow
      obtain ⟨hd, hn⟩ := (mem_progressionRows (by decide)).mp hrow
      apply List.any_eq_true.mpr
      by_cases h0 : fromOrbits n v a = true
      · by_cases h1 : fromOrbits n v (a+d) = true
        · refine ⟨2, by decide, beq_iff_eq.mpr ?_⟩
          exact hred a (a+d) (a+2*d) (by omega) (by omega) hn (by omega) h0 h1
        · refine ⟨1, by decide, beq_iff_eq.mpr ?_⟩
          simpa using Bool.eq_false_of_not_eq_true h1
      · refine ⟨0, by decide, beq_iff_eq.mpr ?_⟩
        simpa using Bool.eq_false_of_not_eq_true h0
    · apply List.all_eq_true.mpr
      rintro ⟨a,d⟩ hrow
      obtain ⟨hd,h⟩ := (mem_progressionRows (by decide)).mp hrow
      obtain ⟨t,ht,hv⟩ := hblue a d hd h
      exact List.any_eq_true.mpr ⟨t,List.mem_range.mpr ht,beq_iff_eq.mpr hv⟩

/-- The Boolean formula on reflection orbits is equivalent to the palindromic coloring question. -/
theorem exists_formula_iff (n : ℕ) :
    (∃ v, orbitFormula n v = true) ↔ PalGood n := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨fromOrbits n v, fromOrbits_pal n v, satisfies_orbitFormula.mp hv⟩
  · rintro ⟨w,hpal,hr,hb⟩
    refine ⟨w, satisfies_orbitFormula.mpr ⟨?_,?_⟩⟩
    · intro x y z hxy hyz hz he hx hy
      rw [orbit_read hpal (by omega)] at hx hy
      rw [orbit_read hpal hz]
      exact hr x y z hxy hyz hz he hx hy
    · intro a d hd h
      obtain ⟨t,ht,hw⟩ := hb a d hd h
      refine ⟨t, ht, ?_⟩
      have hlt : a+t*d < n := by
        have hd := Nat.mul_le_mul_right d (show t ≤ 18 by omega)
        omega
      rwa [orbit_read hpal hlt]

end GreenSparse

#print axioms GreenSparse.pal_slice
#print axioms GreenSparse.exists_formula_iff
