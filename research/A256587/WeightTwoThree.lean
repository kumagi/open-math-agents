import WeightTwo
import OddProgressions

namespace A256587WeightTwoThree
open A256587Centers (term)
open A256587WeightTwo (low oddLow floor_coord)
open A256587OddProgressions (Mat image dot)

def frames : List Mat :=
  [((2,1,1),(1,-1,-1),(0,1,-1)),
   ((1,2,1),(1,-1,1),(1,0,-1)),
   ((1,1,2),(1,1,-1),(1,-1,0)),
   ((2,1,-1),(1,-1,1),(0,1,1)),
   ((1,2,-1),(1,-1,-1),(1,0,1)),
   ((1,1,-2),(1,1,1),(1,-1,0)),
   ((2,-1,1),(1,1,-1),(0,1,1)),
   ((1,-1,2),(1,-1,-1),(1,1,0)),
   ((1,-2,1),(1,1,1),(1,0,-1))]

private theorem norm (f : Mat) (hf : f∈frames) (a b c : ℤ) :
    let u := image f a b c
    u.1^2+2*u.2.1^2+3*u.2.2^2=6*(a^2+b^2+c^2) := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [image,dot] <;> ring

private def fits (u : A256587SquareConstruction.Triple (ZMod 16)) (r : ℕ) :=
  oddLow u.1 ∧ oddLow u.2.1 ∧ oddLow u.2.2 ∧ low u.1+2*low u.2.1+3*low u.2.2=r

private instance (u : A256587SquareConstruction.Triple (ZMod 16)) (r : ℕ) : Decidable (fits u r) := by
  unfold fits oddLow low
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ a b c : ZMod 16, ∀ i : Fin 4,
    let m := ([5,5,13,13][i.val]?.getD 0 : ZMod 16)
    let r := ([30,14,46,30][i.val]?.getD 0 : ℕ)
    a^2+b^2+c^2=m → frames.any (fun f => decide (fits (image f a b c) r))=true := by
  decide +kernel

theorem weight_two_three (n : ℕ) (hn : n%6≤3) :
    ∃ i j k, n=term i+2*term j+3*term k := by
  let i : Fin 4 := ⟨n%6,by omega⟩
  let t : ℕ := [5,5,13,13][i.val]?.getD 0
  let r : ℕ := [30,14,46,30][i.val]?.getD 0
  let m := 16*(n/6)+t
  have elem : n%6=i.val := rfl
  have shell : 6*m=16*n+r := by
    have tab : ∀ j : Fin 4, 6*([5,5,13,13][j.val]?.getD 0 : ℕ) =
        16*j.val+([30,14,46,30][j.val]?.getD 0 : ℕ) := by decide
    have ar : 6*t=16*i.val+r := tab i
    dsimp only [m]
    omega
  have t8 : m%8=5 := by
    dsimp only [m,t]
    generalize i=j
    fin_cases j <;> norm_num <;> omega
  obtain ⟨a,b,c,h⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inr (Or.inl t8))))
  have qt : ((m:ℕ):ZMod 16)=[5,5,13,13][i.val]?.getD 0 := by
    simp only [m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (16:ZMod 16)=0 by decide,zero_mul,zero_add]
    dsimp only [t]
    generalize i=j
    fin_cases j <;> decide
  have eq := congrArg (fun v:ℕ => (v:ZMod 16)) h
  simp only [Nat.cast_add,Nat.cast_pow,qt] at eq
  obtain ⟨f,hf,hrow⟩ := List.any_eq_true.mp (table a b c i eq)
  let v := image f (a:ℤ) b c
  have ce : A256587WeightNine.castVec 16 v=image f (a:ZMod 16) b c := by
    simp [v,A256587WeightNine.castVec,image,dot]
  have fit : fits (A256587WeightNine.castVec 16 v) r := by
    rw [ce]; exact of_decide_eq_true hrow
  obtain ⟨hx,hy,hz,offset⟩ := fit
  obtain ⟨u,hu⟩ := floor_coord v.1 hx
  obtain ⟨w,hw⟩ := floor_coord v.2.1 hy
  obtain ⟨s,hs⟩ := floor_coord v.2.2 hz
  have total : v.1^2+2*v.2.1^2+3*v.2.2^2=16*(n:ℤ)+(r:ℤ) :=
    (norm f hf a b c).trans (by exact_mod_cast (show 6*(a^2+b^2+c^2)=16*n+r by rw [h,shell]))
  change low (v.1:ZMod 16)+2*low (v.2.1:ZMod 16)+3*low (v.2.2:ZMod 16)=r at offset
  rw [hu,hw,hs] at total
  exact ⟨u,w,s,by omega⟩

#print axioms weight_two_three
end A256587WeightTwoThree
