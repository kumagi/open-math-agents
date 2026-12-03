import WeightNine

namespace A256587OddProgressions
open A256587SquareConstruction (Triple)
open A256587Centers (term)

abbrev Mat := Triple (Triple ℤ)
def dot {R : Type} [CommRing R] (r : Triple ℤ) (x y z : R) :=
  (r.1:R)*x+(r.2.1:R)*y+(r.2.2:R)*z

def image {R : Type} [CommRing R] (A : Mat) (x y z : R) : Triple R :=
  (dot A.1 x y z,dot A.2.1 x y z,dot A.2.2 x y z)

def norm {R : Type} [CommRing R] (v : Triple R) := v.1^2+v.2.1^2+v.2.2^2

def mag (small : Bool) : ℕ := if small then 9 else 17

def matrices (small : Bool) : List Mat :=
  if small then
    [((0,0,9),(0,9,0),(9,0,0)),
     ((1,-8,-4),(4,4,-7),(8,-1,4)),
     ((1,-8,4),(4,4,7),(8,-1,-4)),
     ((1,8,-4),(4,-4,-7),(8,1,4)),
     ((1,8,4),(4,-4,7),(8,1,-4)),
     ((1,-4,-8),(4,-7,4),(8,4,-1)),
     ((1,-4,8),(4,-7,-4),(8,4,1)),
     ((1,4,-8),(4,7,4),(8,-4,-1)),
     ((1,4,8),(4,7,-4),(8,-4,1))]
  else
    [((0,0,17),(0,17,0),(17,0,0)),
     ((0,0,17),(8,-15,0),(15,8,0)),
     ((0,8,-15),(0,15,8),(17,0,0)),
     ((0,17,0),(8,0,-15),(15,0,8)),
     ((1,-12,-12),(12,-8,9),(12,9,-8)),
     ((1,-12,12),(12,-8,-9),(12,9,8)),
     ((1,12,-12),(12,-9,-8),(12,8,9)),
     ((1,12,12),(12,-9,8),(12,8,-9)),
     ((8,-12,-9),(9,12,-8),(12,-1,12)),
     ((8,-12,9),(9,12,8),(12,-1,-12)),
     ((8,-9,-12),(9,-8,12),(12,12,-1)),
     ((8,-9,12),(9,-8,-12),(12,12,1)),
     ((8,9,-12),(9,8,12),(12,-12,-1)),
     ((8,9,12),(9,8,-12),(12,-12,1)),
     ((8,12,-9),(9,-12,-8),(12,1,12)),
     ((8,12,9),(9,-12,8),(12,1,-12))]

private theorem matrix_norm (small : Bool) (A : Mat) (hA : A∈matrices small)
    (x y z : ℤ) : norm (image A x y z) = (mag small:ℤ)^2*(x^2+y^2+z^2) := by
  cases small <;> simp only [matrices,Bool.false_eq_true,↓reduceIte,List.mem_cons,
      List.not_mem_nil,or_false] at hA
  · rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [mag,norm,image,dot] <;> ring
  · rcases hA with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [mag,norm,image,dot] <;> ring

def oddCode (x : ZMod 32) : Bool := x^2==17 || x^2==25
def lowCode (x : ZMod 32) : ℕ := if x^2=25 then 9 else 1

def fits (r : ℕ) (v : Triple (ZMod 32)) : Bool :=
  oddCode v.1 && oddCode v.2.1 && oddCode v.2.2 &&
    (lowCode v.1+lowCode v.2.1+lowCode v.2.2==r)

def wanted (small : Bool) (r : ℕ) : Bool :=
  (r==11 || r==19) || (!small && (r==3 || r==27))

-- The norm fixes the unique possible low-square sum on an odd target.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem finite_tables : ∀ small : Bool, ∀ x y z : ZMod 32,
    let r := (((mag small:ZMod 32)^2*(x^2+y^2+z^2)+16).val)
    wanted small r=true → (matrices small).any (fun A => fits r (image A x y z))=true := by
  decide +kernel

private theorem odd_coordinate (x : ℤ) (h : oddCode (x:ZMod 32)=true) :
    ∃ i, Odd (term i) ∧ x^2=16*(term i:ℤ)+(lowCode (x:ZMod 32):ℕ) := by
  have a : (x.natAbs:ℤ)^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
  have cs : (x:ZMod 32)^2=((x.natAbs^2:ℕ):ZMod 32) := by
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using
      (congrArg (fun t:ℤ => (t:ZMod 32)) a).symm
  have eqs : ((x:ZMod 32)^2).val=x.natAbs^2%32 := by rw [cs,ZMod.val_natCast]
  simp only [oddCode,Bool.or_eq_true,beq_iff_eq] at h
  have hnum : x.natAbs^2%32=17 ∨ x.natAbs^2%32=25 := by
    rcases h with h|h <;> rw [←eqs,h] <;> decide
  have odd : x.natAbs%2=1 := by
    by_contra! hh
    have even : x.natAbs%2=0 := by omega
    have r := Nat.pow_mod x.natAbs 2 2
    rw [even] at r
    omega
  obtain ⟨i,hi⟩ := A256587WeightNine.odd_floor odd
  refine ⟨i,⟨term i/2,by omega⟩,?_⟩
  rw [←a]
  norm_cast
  rcases h with h|h
  · have he : x.natAbs^2%32=17 := by rw [←eqs,h]; decide
    have hv : lowCode (x:ZMod 32)=1 := by unfold lowCode; rw [h]; decide
    rw [hv]; omega
  · have he : x.natAbs^2%32=25 := by rw [←eqs,h]; decide
    have hv : lowCode (x:ZMod 32)=9 := by simp [lowCode,h]
    rw [hv]; omega

private theorem cast_image (A : Mat) (x y z : ℤ) :
    A256587WeightNine.castVec 32 (image A x y z)=image A (x:ZMod 32) y z := by
  simp [A256587WeightNine.castVec,image,dot]

theorem all_odd_of_shell (small : Bool) (n r m : ℕ) (hn : n%2=1) (hr : wanted small r=true)
    (shell : (mag small)^2*m=16*n+r) :
    ∃ i j k : ℕ, Odd (term i) ∧ Odd (term j) ∧ Odd (term k) ∧ n=term i+term j+term k := by
  have hrange : r=3 ∨ r=11 ∨ r=19 ∨ r=27 := by
    cases small <;> simp [wanted] at hr <;> omega
  have h8 : m%8=3 := by
    cases small <;> norm_num [mag] at shell <;>
      rcases hrange with h|h|h|h <;> omega
  obtain ⟨a,b,c,he⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inl h8)))
  have e32 : ((mag small:ZMod 32)^2*((a:ZMod 32)^2+(b:ZMod 32)^2+(c:ZMod 32)^2)+16)=(r:ZMod 32) := by
    have ee : ((mag small)^2*(a^2+b^2+c^2)+16)%32=r%32 := by rw [he,shell]; omega
    have ee' := congrArg (fun k : ℕ => (k:ZMod 32)) ee
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ee'
  have tab := finite_tables small a b c
  rw [e32,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : r<32)] at tab
  obtain ⟨A,hA,hrow⟩ := List.any_eq_true.mp (tab hr)
  let v := image A (a:ℤ) b c
  have ce : A256587WeightNine.castVec 32 v=image A (a:ZMod 32) b c := by
    simpa only [v,Int.cast_natCast] using cast_image A (a:ℤ) b c
  rw [←ce] at hrow
  change fits r (A256587WeightNine.castVec 32 v)=true at hrow
  simp only [fits,A256587WeightNine.castVec,Bool.and_eq_true,beq_iff_eq] at hrow
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,sum⟩ := hrow
  obtain ⟨i,hi,ei⟩ := odd_coordinate v.1 hx
  obtain ⟨j,hj,ej⟩ := odd_coordinate v.2.1 hy
  obtain ⟨k,hk,ek⟩ := odd_coordinate v.2.2 hz
  have hnorm : norm v=(16*n+r:ℕ) := by
    rw [matrix_norm small A hA]
    exact_mod_cast (show (mag small)^2*(a^2+b^2+c^2)=16*n+r by rw [he,shell])
  unfold norm at hnorm
  push_cast at hnorm
  exact ⟨i,j,k,hi,hj,hk,by omega⟩

theorem explicit_classes (n : ℕ)
    (classes : n%162=55 ∨ n%162=95 ∨
      n%578=53 ∨ n%578=197 ∨ n%578=343 ∨ n%578=487) :
    ∃ i j k : ℕ, Odd (term i) ∧ Odd (term j) ∧ Odd (term k) ∧ n=term i+term j+term k := by
  rcases classes with h|h|h|h|h|h
  · exact all_odd_of_shell true n 11 ((16*n+11)/81) (by omega) (by decide) (by dsimp [mag]; omega)
  · exact all_odd_of_shell true n 19 ((16*n+19)/81) (by omega) (by decide) (by dsimp [mag]; omega)
  · exact all_odd_of_shell false n 19 ((16*n+19)/289) (by omega) (by decide) (by dsimp [mag]; omega)
  · exact all_odd_of_shell false n 27 ((16*n+27)/289) (by omega) (by decide) (by dsimp [mag]; omega)
  · exact all_odd_of_shell false n 3 ((16*n+3)/289) (by omega) (by decide) (by dsimp [mag]; omega)
  · exact all_odd_of_shell false n 11 ((16*n+11)/289) (by omega) (by decide) (by dsimp [mag]; omega)

#print axioms explicit_classes
end A256587OddProgressions
