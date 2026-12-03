import WeightNine

namespace A256587WeightTwo
open A256587Centers (term)

def low (x : ZMod 16) := (x^2).val
def oddLow (x : ZMod 16) := low x = 1 ∨ low x = 9
private def fits (x y z : ZMod 16) (r : ℕ) :=
  oddLow (x+y) ∧ oddLow (x-y) ∧ oddLow z ∧ low (x+y)+low (x-y)+2*low z=r

private instance (x y z : ZMod 16) (r : ℕ) : Decidable (fits x y z r) := by
  unfold fits oddLow low
  infer_instance

private theorem table : ∀ x y z : ZMod 16, ∀ evenInput : Bool, x^2+y^2+z^2=14 →
    let r := if evenInput then 28 else 12
    fits x y z r ∨ fits y z x r ∨ fits z x y r := by decide +kernel

theorem floor_coord (x : ℤ) (hx : oddLow (x:ZMod 16)) :
    ∃ i, x^2=16*(term i:ℤ)+(low (x:ZMod 16):ℕ) := by
  have a : (x.natAbs:ℤ)^2=x^2 := by rw [Int.natCast_natAbs,sq_abs]
  have cs : (x:ZMod 16)^2=((x.natAbs^2:ℕ):ZMod 16) := by
    simpa only [Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using
      (congrArg (fun t:ℤ => (t:ZMod 16)) a).symm
  have e : low (x:ZMod 16)=x.natAbs^2%16 := by unfold low; rw [cs,ZMod.val_natCast]
  have odd : x.natAbs%2=1 := by
    by_contra! hh
    have zero : x.natAbs%2=0 := by omega
    have p := Nat.pow_mod x.natAbs 2 2
    rw [zero] at p
    rcases hx with h|h <;> omega
  obtain ⟨i,hi⟩ := A256587WeightNine.odd_floor odd
  refine ⟨i,?_⟩
  rw [←a,e,hi]
  norm_cast
  omega

private theorem convert {x y z : ℤ} {n r : ℕ}
    (h : 2*(x^2+y^2+z^2)=16*(n:ℤ)+(r:ℤ))
    (fit : fits x y z r) :
    ∃ i j k, n=term i+term j+2*term k := by
  obtain ⟨hx,hy,hz,offset⟩ := fit
  obtain ⟨i,ei⟩ := floor_coord (x+y) (by simpa only [Int.cast_add] using hx)
  obtain ⟨j,ej⟩ := floor_coord (x-y) (by simpa only [Int.cast_sub] using hy)
  obtain ⟨k,ek⟩ := floor_coord z hz
  simp only [Int.cast_add,Int.cast_sub] at ei ej
  have norm : (x+y)^2+(x-y)^2+2*z^2=16*(n:ℤ)+(r:ℤ) := by nlinarith only [h]
  refine ⟨i,j,k,?_⟩
  rw [ei,ej,ek] at norm
  omega

theorem weight_two (n : ℕ) : ∃ i j k, n=term i+term j+2*term k := by
  let m := 16*(n/2)+14
  obtain ⟨a,b,c,hn⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree m (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp [m]; omega)))))
  have hn16 : (a:ZMod 16)^2+(b:ZMod 16)^2+(c:ZMod 16)^2=14 := by
    simpa [m,show (16:ZMod 16)=0 by decide] using congrArg (fun t:ℕ => (t:ZMod 16)) hn
  let r : ℕ := if n%2=0 then 28 else 12
  have eq : 2*m=16*n+r := by dsimp [m,r]; split <;> omega
  have norm : 2*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2)=16*(n:ℤ)+(r:ℤ) := by
    exact_mod_cast (show 2*(a^2+b^2+c^2)=16*n+r by rw [hn,eq])
  have tab := table a b c (decide (n%2=0)) hn16
  simp only [decide_eq_true_eq] at tab
  rcases tab with ha|hb|hc
  · exact convert norm (by simpa only [Int.cast_natCast] using ha)
  · exact convert (r:=r) (x:=b) (y:=c) (z:=a) (by linarith only [norm]) (by simpa only [Int.cast_natCast] using hb)
  · exact convert (r:=r) (x:=c) (y:=a) (z:=b) (by linarith only [norm]) (by simpa only [Int.cast_natCast] using hc)

#print axioms weight_two
end A256587WeightTwo
