import LegendreBase

namespace A256587SquareConstruction

abbrev Triple (R : Type) := R × R × R

def hopf {R : Type} [CommRing R] (a b c d : R) : Triple R :=
  let w := a^2+b^2-c^2-d^2
  let v := a*c+b*d
  (w+2*v, w-2*v, a*d-b*c)

def trial {R : Type} [CommRing R] (a b c d : R) (j : Fin 6) : Triple R :=
  match j.val with
  | 0 => hopf a b c d
  | 1 => hopf b c a d
  | 2 => hopf c a b d
  | 3 => hopf a b c (-d)
  | 4 => hopf b c a (-d)
  | _ => hopf c a b (-d)

def norm (v : Triple ℤ) := v.1^2 + v.2.1^2 + 8*v.2.2^2

theorem trial_norm (a b c d : ℤ) (j : Fin 6) :
    norm (trial a b c d j) = 2*(a^2+b^2+c^2+d^2)^2 := by
  fin_cases j <;> simp [norm, trial, hopf] <;> ring

def cast8 (v : Triple ℤ) : Triple (ZMod 8) := (v.1,v.2.1,v.2.2)

theorem trial_cast (a b c d : ℤ) (j : Fin 6) :
    cast8 (trial a b c d j) = trial (a : ZMod 8) b c d j := by
  fin_cases j <;> simp [cast8,trial,hopf]

def rootClass (large : Bool) (z : ZMod 8) : Bool :=
  if large then z == 3 || z == 5 else z == 1 || z == 7

def fits (large : Bool) (v : Triple (ZMod 8)) : Bool :=
  rootClass large v.2.2 &&
  ((rootClass large v.1 && rootClass (!large) v.2.1) ||
   (rootClass large v.2.1 && rootClass (!large) v.1))

def represented (q : ℕ) (large : Bool) : Prop :=
  ∃ v : Triple ℤ, norm v = 2*(q:ℤ)^2 ∧ fits large (cast8 v) = true

set_option maxHeartbeats 3000000 in
private theorem congruences : ∀ a b c : ZMod 8, a^2+b^2+c^2=3 →
    (∃ j : Fin 6, fits false (trial a b c 0 j) = true) ∧
    (∃ j : Fin 6, fits true (trial a b c 4 j) = true) ∧
    (∀ large : Bool, ∃ j : Fin 6, fits large (trial a b c 2 j) = true) := by decide

private theorem lift (q m d : ℕ) (hm : m%8=3) (hq : q=m+d^2) (large : Bool)
    (mode : (d=0 ∧ large=false) ∨ (d=4 ∧ large=true) ∨ d=2) : represented q large := by
  obtain ⟨a,b,c,e⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inl hm)))
  have hcast : (m : ZMod 8) = 3 := by
    rw [← ZMod.natCast_mod m 8,hm]
    rfl
  have sum8 : (a:ZMod 8)^2+(b:ZMod 8)^2+(c:ZMod 8)^2=3 := by
    exact_mod_cast (show ((a^2+b^2+c^2:ℕ):ZMod 8)=3 by rw [e,hcast])
  have tab := congruences a b c sum8
  obtain ⟨j,hj⟩ : ∃ j : Fin 6, fits large (trial (a:ZMod 8) b c (d:ZMod 8) j)=true := by
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|rfl
    · exact tab.1
    · exact tab.2.1
    · exact tab.2.2 large
  refine ⟨trial a b c d j,?_,?_⟩
  · rw [trial_norm]
    have hz : (q:ℤ)=(a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 := by exact_mod_cast (hq.trans (by rw [e]))
    rw [hz]
  · simpa only [trial_cast,Int.cast_natCast] using hj

private theorem eleven : ∀ large : Bool, represented 11 large := by
  intro large
  cases large
  · exact ⟨(3,15,1),by decide,by decide⟩
  · exact ⟨(1,13,3),by decide,by decide⟩

theorem both_of_three_mod_four (q : ℕ) (hq : q%4=3) (hmin : 7≤q) (large : Bool) :
    represented q large := by
  by_cases h7 : q%8=7
  · exact lift q (q-4) 2 (by omega) (by omega) large (Or.inr (Or.inr rfl))
  by_cases h11 : q=11
  · subst q; exact eleven large
  have hn : 19≤q := by omega
  cases large
  · exact lift q q 0 (by omega) (by omega) false (Or.inl ⟨rfl,rfl⟩)
  · exact lift q (q-16) 4 (by omega) (by omega) true (Or.inr (Or.inl ⟨rfl,rfl⟩))


def scale {R : Type} [CommRing R] (k : R) (v : Triple R) : Triple R :=
  (k*v.1,k*v.2.1,k*v.2.2)

private theorem scaling_table : ∀ k : ZMod 8, k^2=1 → ∀ target : Bool,
    ∃ source : Bool, ∀ x y z : ZMod 8, fits source (x,y,z)=true →
      fits target (scale k (x,y,z))=true := by decide

theorem scale_both (q k : ℕ) (hk : k%2=1) (both : ∀ l, represented q l) :
    ∀ l, represented (q*k) l := by
  intro target
  have hs : (k:ZMod 8)^2=1 := by
    rw [←ZMod.natCast_mod k 8]
    have h : k%8=1 ∨ k%8=3 ∨ k%8=5 ∨ k%8=7 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  obtain ⟨source,tab⟩ := scaling_table k hs target
  obtain ⟨⟨x,y,z⟩,hn,hf⟩ := both source
  refine ⟨scale (k:ℤ) (x,y,z),?_,?_⟩
  · dsimp [scale,norm] at hn ⊢
    linear_combination (k:ℤ)^2 * hn
  · simpa [scale,cast8] using tab x y z hf

theorem square_witness (q p : ℕ) (hodd : q%2=1) (hp : p%4=3) (hdiv : p∣q)
    (hq : q≠3) : represented q true := by
  obtain ⟨k,rfl⟩ := hdiv
  have hk : k%2=1 := by
    by_contra! h
    have he : k%2=0 := by omega
    simp [Nat.mul_mod,he] at hodd
  by_cases hmin : 7≤p
  · exact scale_both p k hk (both_of_three_mod_four p hp hmin) true
  have he : p=3 := by omega
  subst p
  by_cases h3 : (3*k)%4=3
  · exact both_of_three_mod_four (3*k) h3 (by omega) true
  have rem : k%4=3 := by omega
  by_cases hlarge : 7≤k
  · rw [Nat.mul_comm]
    exact scale_both k 3 (by decide) (both_of_three_mod_four k rem hlarge) true
  have small : k=3 := by omega
  subst k
  exact ⟨(3,9,3),by decide,by decide⟩

theorem three_fails : ¬represented 3 true := by
  rintro ⟨⟨x,y,z⟩,hn,hf⟩
  dsimp [norm] at hn
  have hz : -1≤z ∧ z≤1 := by
    constructor <;> by_contra! h
    · nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg (show 0≤ -z-2 by omega) (show 0≤ -z+2 by omega)]
    · nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg (show 0≤z-2 by omega) (show 0≤z+2 by omega)]
  obtain ⟨lo,hi⟩ := hz
  have hb : rootClass true (z : ZMod 8)=false := by interval_cases z <;> decide
  simp [fits,cast8,hb] at hf

#print axioms square_witness
#print axioms three_fails

end A256587SquareConstruction
