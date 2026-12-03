import WeightTwo
import OddProgressions

namespace A256587WeightFive
open A256587Centers (term)
open A256587WeightTwo (low oddLow floor_coord)
open A256587WeightNine (homogeneous shift shift_mod_five mixed_shell)
open A256587OddProgressions (Mat image dot)

private def frames : List Mat :=
  [((1,2,0),(2,-1,0),(0,0,1)), ((1,-2,0),(2,1,0),(0,0,1)),
   ((0,1,2),(0,2,-1),(1,0,0)), ((0,1,-2),(0,2,1),(1,0,0)),
   ((2,0,1),(-1,0,2),(0,1,0)), ((-2,0,1),(1,0,2),(0,1,0))]

private theorem norm (f : Mat) (hf : f∈frames) (a b c : ℤ) :
    let u := image f a b c
    u.1^2+u.2.1^2+5*u.2.2^2=5*(a^2+b^2+c^2) := by
  simp only [frames,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [image,dot] <;> ring

private def fits (u : A256587SquareConstruction.Triple (ZMod 16)) (r : ℕ) :=
  oddLow u.1 ∧ oddLow u.2.1 ∧ oddLow u.2.2 ∧ low u.1+low u.2.1+5*low u.2.2=r
private instance (u : A256587SquareConstruction.Triple (ZMod 16)) (r : ℕ) : Decidable (fits u r) := by
  unfold fits oddLow low; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table : ∀ a b c : ZMod 16, ∀ i : Fin 5,
    let m := ([3,11,3,11,3][i.val]?.getD 0 : ZMod 16)
    let r := ([15,23,63,7,47][i.val]?.getD 0 : ℕ)
    a^2+b^2+c^2=m → (i=0 ∨ homogeneous a b c=false) →
    frames.any (fun f => decide (fits (image f a b c) r))=true := by decide +kernel

private def W (n : ℕ) := ∃ i j k, n=term i+term j+5*term k

private theorem convert (n : ℕ) (a b c : ℤ) (i : Fin 5)
    (h : a^2+b^2+c^2=16*((n/5:ℕ):ℤ)+([3,11,19,11,19][i.val]?.getD 0 : ℤ))
    (mix : i=0 ∨ homogeneous a b c=false)
    (hc : n%5=[0,2,2,3,3][i.val]?.getD 0) : W n := by
  let r : ℕ := [15,23,63,7,47][i.val]?.getD 0
  have qt : (([3,11,19,11,19][i.val]?.getD 0 : ℤ):ZMod 16)=[3,11,3,11,3][i.val]?.getD 0 := by
    fin_cases i <;> decide
  have ar : 5*([3,11,19,11,19][i.val]?.getD 0 : ℤ)=16*(n%5:ℕ)+(r:ℤ) := by
    rw [hc]
    dsimp only [r]
    fin_cases i <;> decide
  have eq := congrArg (fun v:ℤ => (v:ZMod 16)) h
  simp only [Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,show (16:ZMod 16)=0 by decide,
    zero_mul,zero_add,qt] at eq
  obtain ⟨f,hf,hrow⟩ := List.any_eq_true.mp (table a b c i eq mix)
  let v := image f a b c
  have ce : A256587WeightNine.castVec 16 v=image f (a:ZMod 16) b c := by
    simp [v,A256587WeightNine.castVec,image,dot]
  have fit : fits (A256587WeightNine.castVec 16 v) r := by rw [ce]; exact of_decide_eq_true hrow
  obtain ⟨hx,hy,hz,off⟩ := fit
  obtain ⟨u,hu⟩ := floor_coord v.1 hx
  obtain ⟨w,hw⟩ := floor_coord v.2.1 hy
  obtain ⟨s,hs⟩ := floor_coord v.2.2 hz
  have hn := norm f hf a b c
  change v.1^2+v.2.1^2+5*v.2.2^2=5*(a^2+b^2+c^2) at hn
  change low (v.1:ZMod 16)+low (v.2.1:ZMod 16)+5*low (v.2.2:ZMod 16)=r at off
  rw [hu,hw,hs,h] at hn
  exact ⟨u,w,s,by omega⟩

theorem weight_five (n : ℕ) (hc : n%5=0 ∨ n%5=2 ∨ n%5=3) :
    ∃ i j k, n=term i+term j+5*term k := by
  rcases hc with h|h
  · let m := 16*(n/5)+3
    obtain ⟨a,b,c,hh⟩ := A256587WeightedLegendre.three_squares_of_squarefree
      A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inl (by dsimp [m]; omega))))
    have eq : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=16*((n/5:ℕ):ℤ)+3 := by exact_mod_cast hh
    exact convert n a b c 0 eq (Or.inl rfl) h
  · let t := shift (n/5) 11
    let m := 16*(n/5)+t
    have ht : t=19 ∨ t=11 := by dsimp [t,shift]; split <;> simp
    obtain ⟨a,b,c,he,hm⟩ := mixed_shell m (by dsimp [m]; omega) (shift_mod_five (n/5) 11 (by decide))
    have eq : a^2+b^2+c^2=16*((n/5:ℕ):ℤ)+(t:ℤ) := by simpa [m] using he
    rcases h with h|h <;> rcases ht with ht|ht <;> rw [ht] at eq
    · exact convert n a b c 2 eq (Or.inr hm) h
    · exact convert n a b c 1 eq (Or.inr hm) h
    · exact convert n a b c 4 eq (Or.inr hm) h
    · exact convert n a b c 3 eq (Or.inr hm) h

#print axioms weight_five
end A256587WeightFive
