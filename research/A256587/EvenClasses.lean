import OddProgressions

namespace A256587EvenClasses
open A256587OddProgressions
open A256587Centers (term)

abbrev Frame := Mat × Bool

def frames : List Frame :=
  [(((0,0,27),(0,27,0),(27,0,0)),false),
   (((27,0,0),(0,0,27),(0,27,0)),true),
   (((10,10,23),(25,-2,-10),(2,-25,10)),false),
   (((2,7,26),(14,22,-7),(23,-14,2)),false),
   (((9,-18,-18),(18,-9,18),(18,18,-9)),false),
   (((25,2,-10),(2,25,10),(10,-10,23)),true),
   (((2,14,23),(7,22,-14),(26,-7,2)),false),
   (((14,7,22),(23,-2,-14),(2,-26,7)),false),
   (((2,-10,-25),(10,-23,10),(25,10,-2)),false),
   (((3,12,24),(12,21,-12),(24,-12,3)),false),
   (((9,18,18),(18,-18,9),(18,9,-18)),false),
   (((2,-14,-23),(7,-22,14),(26,7,-2)),false),
   (((10,-2,25),(10,25,-2),(23,-10,-10)),false)]

def geom (f : Frame) (x y z : ℤ) : Prop :=
  let v := image f.1 x y z
  if f.2 then v.1^2≤v.2.1^2 ∧ v.1^2≤v.2.2^2
  else v.2.1^2≤v.1^2 ∧ v.2.2^2≤v.1^2

set_option maxHeartbeats 3000000 in
private theorem geometry (f : Frame) (hf : f∈frames) (x y z : ℤ)
    (hx : 0≤x) (hy : x≤y) (hz : y≤z) :
    A256587OddProgressions.norm (image f.1 x y z)=729*(x^2+y^2+z^2) ∧ geom f x y z := by
  let a := y-x
  let b := z-y
  have ha : 0≤a := by dsimp [a]; omega
  have hb : 0≤b := by dsimp [b]; omega
  have yy : y=x+a := by dsimp [a]; ring
  have zz : z=x+a+b := by dsimp [a,b]; ring
  rw [zz,yy]
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [A256587OddProgressions.norm,image,dot,geom] <;>
    repeat' apply And.intro
  all_goals nlinarith only [sq_nonneg x,sq_nonneg a,sq_nonneg b,mul_nonneg hx ha,mul_nonneg hx hb,mul_nonneg ha hb]

def evenLow (v : ZMod 32) : ℕ := if v^2=9 then 9 else 1

def accepts (r : ℕ) (v : A256587SquareConstruction.Triple (ZMod 32)) : Bool :=
  ((v.1^2==1) || (v.1^2==9)) && oddCode v.2.1 && oddCode v.2.2 &&
    (evenLow v.1+lowCode v.2.1+lowCode v.2.2==r)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certified : ∀ x y z : ZMod 32,
    let r := (729*(x^2+y^2+z^2)).val
    (r=11 ∨ r=19) → frames.any (fun f => accepts r (image f.1 x y z))=true := by
  decide +kernel

private theorem first_floor (x : ℤ) (h : (x:ZMod 32)^2=1 ∨ (x:ZMod 32)^2=9) :
    ∃ i, x^2=16*(term i:ℤ)+(evenLow (x:ZMod 32):ℕ) := by
  have a : (x.natAbs:ℤ)^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
  have cs : (x:ZMod 32)^2=((x.natAbs^2:ℕ):ZMod 32) := by
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using
      (congrArg (fun t:ℤ => (t:ZMod 32)) a).symm
  have eqs : ((x:ZMod 32)^2).val=x.natAbs^2%32 := by rw [cs,ZMod.val_natCast]
  have hnum : x.natAbs^2%32=1 ∨ x.natAbs^2%32=9 := by
    rcases h with h|h <;> rw [←eqs,h] <;> decide
  have odd : x.natAbs%2=1 := by
    by_contra! hh
    have even : x.natAbs%2=0 := by omega
    have rr := Nat.pow_mod x.natAbs 2 2
    rw [even] at rr
    omega
  obtain ⟨i,hi⟩ := A256587WeightNine.odd_floor odd
  refine ⟨i,?_⟩
  rw [←a]
  norm_cast
  rcases h with h|h
  · have he : x.natAbs^2%32=1 := by rw [←eqs,h]; decide
    have hv : evenLow (x:ZMod 32)=1 := by unfold evenLow; rw [h]; decide
    rw [hv]; omega
  · have he : x.natAbs^2%32=9 := by rw [←eqs,h]; decide
    have hv : evenLow (x:ZMod 32)=9 := by simp [evenLow,h]
    rw [hv]; omega

private theorem sorted_three (m : ℕ) (h : m%8=3) :
    ∃ a b c : ℕ, a≤b ∧ b≤c ∧ a^2+b^2+c^2=m := by
  obtain ⟨a,b,c,he⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inl h)))
  rcases le_total a b with ab|ba <;> rcases le_total b c with bc|cb <;>
    rcases le_total a c with ac|ca
  all_goals first
    | exact ⟨a,b,c,by omega,by omega,by omega⟩
    | exact ⟨a,c,b,by omega,by omega,by omega⟩
    | exact ⟨b,a,c,by omega,by omega,by omega⟩
    | exact ⟨b,c,a,by omega,by omega,by omega⟩
    | exact ⟨c,a,b,by omega,by omega,by omega⟩
    | exact ⟨c,b,a,by omega,by omega,by omega⟩

def original (n : ℕ) := ∃ i j k, term i ≤ term j ∧ term j ≤ term k ∧ Odd (term j) ∧
  n=term i+term j+term k

private theorem arrange {n i j k : ℕ} (hn : n=term i+term j+term k)
    (hj : Odd (term j)) (hk : Odd (term k))
    (hh : (term i ≤ term j ∧ term i ≤ term k) ∨ (term j ≤ term i ∧ term k ≤ term i)) :
    original n := by
  rcases hh with h|h <;> rcases le_total (term j) (term k) with h'|h'
  · exact ⟨i,j,k,h.1,h',hj,hn⟩
  · exact ⟨i,k,j,h.2,h',hk,by omega⟩
  · exact ⟨j,k,i,h',h.2,hk,by omega⟩
  · exact ⟨k,j,i,h',h.1,hj,by omega⟩

theorem original_of_shell (n r m : ℕ) (hn : n%2=0) (hr : r=11 ∨ r=19)
    (shell : 729*m=16*n+r) : original n := by
  have h8 : m%8=3 := by rcases hr with rfl|rfl <;> omega
  obtain ⟨a,b,c,hab,hbc,he⟩ := sorted_three m h8
  have e32 : (729:ZMod 32)*((a:ZMod 32)^2+(b:ZMod 32)^2+(c:ZMod 32)^2)=(r:ZMod 32) := by
    have ee : (729*(a^2+b^2+c^2))%32=r%32 := by rw [he,shell]; omega
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun k : ℕ => (k:ZMod 32)) ee
  have tab := certified a b c
  rw [e32,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : r<32)] at tab
  obtain ⟨f,hf,hrow⟩ := List.any_eq_true.mp (tab hr)
  let v := image f.1 (a:ℤ) b c
  have ce : A256587WeightNine.castVec 32 v=image f.1 (a:ZMod 32) b c := by
    simpa only [v,Int.cast_natCast] using cast_image f.1 (a:ℤ) b c
  rw [←ce] at hrow
  simp only [accepts,A256587WeightNine.castVec,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hrow
  obtain ⟨⟨⟨hx,hy⟩,hz⟩,sum⟩ := hrow
  obtain ⟨i,ei⟩ := first_floor v.1 hx
  obtain ⟨j,hj,ej⟩ := odd_coordinate v.2.1 hy
  obtain ⟨k,hk,ek⟩ := odd_coordinate v.2.2 hz
  obtain ⟨nval,order⟩ := geometry f hf a b c (by positivity) (by exact_mod_cast hab) (by exact_mod_cast hbc)
  change A256587OddProgressions.norm v=729*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2) at nval
  have ell : A256587OddProgressions.norm v=16*(n:ℤ)+(r:ℤ) := nval.trans (by exact_mod_cast
    (show 729*(a^2+b^2+c^2)=16*n+r by rw [he,shell]))
  unfold A256587OddProgressions.norm at ell
  apply arrange (i:=i) (j:=j) (k:=k) (by omega) hj hk
  change (if f.2 then v.1^2≤v.2.1^2 ∧ v.1^2≤v.2.2^2
    else v.2.1^2≤v.1^2 ∧ v.2.2^2≤v.1^2) at order
  have l0 : evenLow (v.1:ZMod 32)≤9 := by unfold evenLow; split <;> decide
  have ll (x : ZMod 32) : lowCode x≤9 := by unfold lowCode; split <;> decide
  have l1 := ll (v.2.1:ZMod 32)
  have l2 := ll (v.2.2:ZMod 32)
  split at order
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem explicit_even (n : ℕ) (h : n%1458=136 ∨ n%1458=500) : original n := by
  rcases h with h|h
  · exact original_of_shell n 11 ((16*n+11)/729) (by omega) (Or.inl rfl) (by omega)
  · exact original_of_shell n 19 ((16*n+19)/729) (by omega) (Or.inr rfl) (by omega)

#print axioms explicit_even
end A256587EvenClasses
