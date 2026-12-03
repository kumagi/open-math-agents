import LegendreBase
import Centers
import SquareConstruction

namespace A256587WeightNine
open A256587SquareConstruction (Triple)

def cycle {R : Type} (x y z : R) (i : Fin 3) : Triple R :=
  match i.val with
  | 0 => (x,y,z)
  | 1 => (y,z,x)
  | _ => (z,x,y)

def ss {R : Type} [CommRing R] (v : Triple R) := v.1^2+v.2.1^2+v.2.2^2

private theorem perm_norm (x y z : ℤ) (i : Fin 3) :
    ss (cycle x y z i) = x^2+y^2+z^2 := by
  fin_cases i <;> simp [ss,cycle] <;> ring

def mix {R : Type} [CommRing R] (x y z : R) (neg : Bool) : Triple R :=
  let w := if neg then -z else z
  (5*x,3*y+4*w,-4*y+3*w)

private theorem mix_norm (x y z : ℤ) (neg : Bool) :
    ss (mix x y z neg)=25*(x^2+y^2+z^2) := by cases neg <;> simp [mix,ss] <;> ring

def homogeneous (x y z : ZMod 16) : Bool := x^2==y^2 && y^2==z^2

private theorem five_table : ∀ x y z : ZMod 5,
    (ss (x,y,z)=0 ∨ ss (x,y,z)=1 ∨ ss (x,y,z)=4) →
    ∃ i : Fin 3, ∃ f : Bool,
      let v := cycle x y z i
      mix v.1 v.2.1 v.2.2 f=(0,0,0) := by decide

private theorem flip : ∀ x y z : ZMod 16, ∀ f : Bool,
    (ss (x,y,z)=3 ∨ ss (x,y,z)=11) → homogeneous x y z=true →
    let t := mix x y z f
    homogeneous (13*t.1) (13*t.2.1) (13*t.2.2)=false := by decide

def castVec (m : ℕ) (v : Triple ℤ) : Triple (ZMod m) := (v.1,v.2.1,v.2.2)

private theorem mix_cast (m : ℕ) (x y z : ℤ) (f : Bool) :
    castVec m (mix x y z f)=mix (x:ZMod m) y z f := by
  cases f <;> simp [castVec,mix]

private theorem rotate_mixed (M : ℕ) (a b c : ℤ) (f : Bool)
    (hn : a^2+b^2+c^2=(M:ℤ)) (hm : M%8=3)
    (hd : mix (a:ZMod 5) b c f=(0,0,0)) (hh : homogeneous a b c=true) :
    ∃ x y z : ℤ, x^2+y^2+z^2=(M:ℤ) ∧ homogeneous x y z=false := by
  let v := mix a b c f
  have hz : castVec 5 v=(0,0,0) := (mix_cast 5 a b c f).trans hd
  have decomp (t : ℤ) (ht : (t:ZMod 5)=0) : ∃ u : ℤ, t=5*u :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mp ht
  obtain ⟨x,hx⟩ := decomp v.1 (congrArg Prod.fst hz)
  obtain ⟨y,hy⟩ := decomp v.2.1 (congrArg (fun u => u.2.1) hz)
  obtain ⟨z,hz'⟩ := decomp v.2.2 (congrArg (fun u => u.2.2) hz)
  have hnorm : ss v=25*(a^2+b^2+c^2) := mix_norm a b c f
  unfold ss at hnorm
  rw [hx,hy,hz',hn] at hnorm
  refine ⟨x,y,z,by linarith only [hnorm],?_⟩
  have res : (M:ZMod 16)=3 ∨ (M:ZMod 16)=11 := by
    rw [←ZMod.natCast_mod M 16]
    have r : M%16=3 ∨ M%16=11 := by omega
    rcases r with r|r <;> rw [r] <;> decide
  have castnorm : ss ((a:ZMod 16),b,c)=(M:ZMod 16) := by
    simpa [ss] using congrArg (fun u : ℤ => (u:ZMod 16)) hn
  have hflip := flip a b c f (castnorm ▸ res) hh
  change homogeneous (13*(mix (a:ZMod 16) b c f).1)
    (13*(mix (a:ZMod 16) b c f).2.1) (13*(mix (a:ZMod 16) b c f).2.2)=false at hflip
  rw [←mix_cast] at hflip
  change homogeneous (13*(v.1:ZMod 16)) (13*(v.2.1:ZMod 16)) (13*(v.2.2:ZMod 16))=false at hflip
  have mul13 (v : ZMod 16) : 13*(5*v)=v := by rw [←mul_assoc,show (13*5:ZMod 16)=1 by decide,one_mul]
  simpa only [hx,hy,hz',Int.cast_mul,Int.cast_ofNat,mul13] using hflip

private theorem homo_cycle (x y z : ZMod 16) (h : homogeneous x y z=true) :
    homogeneous y z x=true ∧ homogeneous z x y=true := by
  simp only [homogeneous,Bool.and_eq_true,beq_iff_eq] at h ⊢
  exact ⟨⟨h.2,(h.1.trans h.2).symm⟩,⟨(h.1.trans h.2).symm,h.1⟩⟩

theorem mixed_shell (M : ℕ) (h8 : M%8=3)
    (h5 : (M:ZMod 5)=0 ∨ (M:ZMod 5)=1 ∨ (M:ZMod 5)=4) :
    ∃ x y z : ℤ, x^2+y^2+z^2=(M:ℤ) ∧ homogeneous x y z=false := by
  obtain ⟨x,y,z,h⟩ := A256587WeightedLegendre.three_squares_of_squarefree
    A256587WeightedLegendre.three_squares_squarefree M (Or.inr (Or.inr (Or.inl h8)))
  have hx : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(M:ℤ) := by exact_mod_cast h
  by_cases mixed : homogeneous x y z=false
  · exact ⟨x,y,z,hx,by simpa using mixed⟩
  have s5 : ss ((x:ZMod 5),y,z)=(M:ZMod 5) := by simpa [ss] using congrArg (fun t : ℕ => (t:ZMod 5)) h
  obtain ⟨i,f,tab⟩ := five_table x y z (s5 ▸ h5)
  have hh : homogeneous x y z=true := by simpa using mixed
  have next := homo_cycle x y z hh
  fin_cases i <;> simp only [cycle] at tab
  · exact rotate_mixed M x y z f hx h8 (by simpa using tab) (by simpa using hh)
  · exact rotate_mixed M y z x f (by linarith only [hx]) h8 (by simpa using tab) (by simpa using next.1)
  · exact rotate_mixed M z x y f (by linarith only [hx]) h8 (by simpa using tab) (by simpa using next.2)

def low (x : ℕ) := x^2%16
def usable (x y z R : ℕ) : Prop := z%3=0 ∧ low x+low y+9*low (z/3)=R

instance (x y z R : ℕ) : Decidable (usable x y z R) := by unfold usable; infer_instance

set_option maxHeartbeats 0 in
private theorem select_row : ∀ x y z : Fin 24, ∀ choice : Bool,
    let a := (x:ℕ); let b := (y:ℕ); let c := (z:ℕ)
    let R := if choice then 19 else 91
    (a^2+b^2+c^2)%3=1 → (low a+low b+low c)%16=R%16 →
    ¬(low a=low b ∧ low b=low c) →
    usable a b c R ∨ usable b c a R ∨ usable c a b R := by decide +kernel

private theorem low_shift (a k : ℕ) : low (a+8*k)=low a := by
  unfold low
  rw [show (a+8*k)^2=a^2+(a*k+4*k^2)*16 by ring]; simp

private theorem low_reduce (x : ℕ) :
    low x=low (x%24) ∧ low (x/3)=low ((x%24)/3) := by
  have e : x%24+24*(x/24)=x := Nat.mod_add_div _ _
  have h := low_shift (x%24) (3*(x/24))
  have h' := low_shift ((x%24)/3) (x/24)
  rw [show x%24+8*(3*(x/24))=x by omega] at h
  rw [show x%24/3+8*(x/24)=x/3 by omega] at h'
  exact ⟨h,h'⟩

private theorem choose_large (a b c R : ℕ)
    (hR : R=19 ∨ R=91) (h3 : (a^2+b^2+c^2)%3=1)
    (h16 : (low a+low b+low c)%16=R%16) (hm : ¬(low a=low b ∧ low b=low c)) :
    usable a b c R ∨ usable b c a R ∨ usable c a b R := by
  let small (x : ℕ) : Fin 24 := ⟨x%24,Nat.mod_lt _ (by decide)⟩
  have hmod (x : ℕ) : (x%24)%3=x%3 := by omega
  have tab := select_row (small a) (small b) (small c) (decide (R=19))
  dsimp only [small] at tab
  have target : (if decide (R=19)=true then 19 else 91)=R := by
    rcases hR with rfl|rfl <;> decide
  rw [target] at tab
  simp only [←(low_reduce a).1,←(low_reduce b).1,←(low_reduce c).1] at tab
  have q : ((a%24)^2+(b%24)^2+(c%24)^2)%3=1 := by
    simpa only [Nat.add_mod,Nat.pow_mod,hmod,Nat.mod_mod] using h3
  have result := tab q h16 hm
  simpa only [usable,hmod,←(low_reduce a).1,←(low_reduce b).1,←(low_reduce c).1,
    ←(low_reduce a).2,←(low_reduce b).2,←(low_reduce c).2] using result

theorem odd_floor {u : ℕ} (hu : u%2=1) :
    ∃ i, A256587Centers.term i=u^2/16 := by
  by_cases small : u<3
  · have e : u=1 := by omega
    exact ⟨0,by rw [e]; decide⟩
  · exact ⟨(u-3)/2,by rw [A256587Centers.term_square,show 2*((u-3)/2)+3=u by omega]⟩

private theorem convert_floor {a b c n R : ℕ}
    (h : a^2+b^2+c^2=16*n+R) (fit : usable a b c R) (r8 : R%8=3) :
    ∃ i j k, n=A256587Centers.term i+A256587Centers.term j+9*A256587Centers.term k := by
  obtain ⟨div3,offset⟩ := fit
  have odd : a%2=1 ∧ b%2=1 ∧ c%2=1 := by
    have tab : ∀ x y z : Fin 8, ((x:ℕ)^2+(y:ℕ)^2+(z:ℕ)^2)%8=3 →
        (x:ℕ)%2=1 ∧ (y:ℕ)%2=1 ∧ (z:ℕ)%2=1 := by decide
    have ha : (a^2+b^2+c^2)%8=3 := by omega
    have red : ((a%8)^2+(b%8)^2+(c%8)^2)%8=3 := by
      simpa only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using ha
    have res := tab ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨c%8,by omega⟩ red
    dsimp only at res
    omega
  let t := c/3
  have eqc : c=3*t := by dsimp [t]; omega
  have hp : t%2=1 := by omega
  obtain ⟨i,hi⟩ := odd_floor odd.1
  obtain ⟨j,hj⟩ := odd_floor odd.2.1
  obtain ⟨k,hk⟩ := odd_floor hp
  refine ⟨i,j,k,?_⟩
  rw [hi,hj,hk]
  have c2 : c^2=9*t^2 := by rw [eqc]; ring
  change low a+low b+9*low t=R at offset
  unfold low at offset
  omega

private theorem lowcode (t : ℤ) : (t:ZMod 16)^2=(low t.natAbs:ℕ) := by
  have a : (t.natAbs:ℤ)^2=t^2 := by rw [Int.natCast_natAbs,sq_abs]
  have h := congrArg (fun v : ℤ => (v:ZMod 16)) a
  simpa only [low,ZMod.natCast_mod,Nat.cast_pow,Int.cast_natCast,Int.cast_pow] using h.symm

private theorem natural_mixed (M : ℕ) (h8 : M%8=3)
    (h5 : (M:ZMod 5)=0 ∨ (M:ZMod 5)=1 ∨ (M:ZMod 5)=4) :
    ∃ a b c : ℕ, a^2+b^2+c^2=M ∧ ¬(low a=low b ∧ low b=low c) := by
  obtain ⟨x,y,z,h,mix⟩ := mixed_shell M h8 h5
  let a := x.natAbs
  let b := y.natAbs
  let c := z.natAbs
  have norm : a^2+b^2+c^2=M := by
    have e : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(M:ℤ) := by
      simpa only [a,b,c,Int.natCast_natAbs,sq_abs] using h
    exact_mod_cast e
  have mix' : ¬(low a=low b ∧ low b=low c) := by
    rintro ⟨h1,h2⟩
    change low x.natAbs=low y.natAbs at h1
    change low y.natAbs=low z.natAbs at h2
    simp only [homogeneous,lowcode,h1,h2,beq_self_eq_true,Bool.and_self] at mix
    contradiction
  exact ⟨a,b,c,norm,mix'⟩

def shift (n other : ℕ) := if n%5≤2 then 19 else other

theorem shift_mod_five (n other : ℕ) (ho : other%5=1) :
    let M := 16*n+shift n other
    (M:ZMod 5)=0 ∨ (M:ZMod 5)=1 ∨ (M:ZMod 5)=4 := by
  dsimp only
  let R := shift n other
  have em : (16*n+R)%5=(n%5+(R%5))%5 := by
    rw [show 16*n+R=(n%5+(R%5))+(3*n+n/5+R/5)*5 by omega]
    simp
  have tab : ∀ a : Fin 5, let r : ℕ := if (a:ℕ)≤2 then 4 else 1
      ((a:ℕ)+r)%5=0 ∨ ((a:ℕ)+r)%5=1 ∨ ((a:ℕ)+r)%5=4 := by decide
  have hr : R%5=(if n%5≤2 then 4 else 1) := by dsimp [R,shift]; split <;> simp [ho]
  have h := tab ⟨n%5,by omega⟩
  change ((16*n+R:ℕ):ZMod 5)=0 ∨ _=1 ∨ _=4
  rw [←ZMod.natCast_mod (16*n+R) 5,em,hr]
  rcases h with h|h|h <;> dsimp only at h <;> rw [h] <;> decide

theorem weight_nine (n : ℕ) (hn : n%3=0) :
    ∃ i j k, n=A256587Centers.term i+A256587Centers.term j+9*A256587Centers.term k := by
  let R : ℕ := shift n 91
  let M := 16*n+R
  have hr : R=19 ∨ R=91 := by dsimp [R,shift]; split <;> simp
  have h8 : M%8=3 := by dsimp [M]; rcases hr with h|h <;> omega
  obtain ⟨a,b,c,norm,mix'⟩ := natural_mixed M h8 (shift_mod_five n 91 (by decide))
  have three : (a^2+b^2+c^2)%3=1 := by rw [norm]; dsimp [M]; rcases hr with h|h <;> omega
  have sixteen : (low a+low b+low c)%16=R%16 := by
    have e : (a^2+b^2+c^2)%16=R%16 := by rw [norm]; dsimp [M]; omega
    simpa only [low,Nat.add_mod,Nat.mod_mod] using e
  have r8 : R%8=3 := by rcases hr with h|h <;> rw [h]
  rcases choose_large a b c R hr three sixteen mix' with row|row|row
  · exact convert_floor norm row r8
  · exact convert_floor (by dsimp [M] at norm; linarith only [norm] : b^2+c^2+a^2=16*n+R) row r8
  · exact convert_floor (by dsimp [M] at norm; linarith only [norm] : c^2+a^2+b^2=16*n+R) row r8

theorem unweighted (n : ℕ) :
    ∃ i j k, n=A256587Centers.term i+A256587Centers.term j+A256587Centers.term k := by
  let R := shift n 11
  let M := 16*n+R
  have hr : R=19 ∨ R=11 := by dsimp [R,shift]; split <;> simp
  have h8 : M%8=3 := by dsimp [M]; rcases hr with h|h <;> omega
  obtain ⟨a,b,c,hn,hm⟩ := natural_mixed M h8 (shift_mod_five n 11 (by decide))
  have tab : ∀ a b c : Fin 16, ∀ f : Bool, let R : ℕ := if f then 19 else 11
      (low a+low b+low c)%16=R%16 → ¬(low a=low b ∧ low b=low c) →
      low a+low b+low c=R ∧ (a:ℕ)%2=1 ∧ (b:ℕ)%2=1 ∧ (c:ℕ)%2=1 := by decide +kernel
  have low16 (t : ℕ) : low (t%16)=low t := by simp only [low,←Nat.pow_mod]
  have h := tab ⟨a%16,by omega⟩ ⟨b%16,by omega⟩ ⟨c%16,by omega⟩ (decide (R=19))
  dsimp only at h
  have target : (if decide (R=19)=true then 19 else 11)=R := by
    rcases hr with h|h <;> rw [h] <;> decide
  simp only [target,low16] at h
  have e : (a^2+b^2+c^2)%16=R%16 := by rw [hn]; dsimp [M]; omega
  have er : (low a+low b+low c)%16=R%16 := by simpa only [low,Nat.add_mod,Nat.mod_mod] using e
  obtain ⟨hR,ha,hb,hc⟩ := h er hm
  obtain ⟨i,hi⟩ := odd_floor (show a%2=1 by omega)
  obtain ⟨j,hj⟩ := odd_floor (show b%2=1 by omega)
  obtain ⟨k,hk⟩ := odd_floor (show c%2=1 by omega)
  refine ⟨i,j,k,?_⟩
  rw [hi,hj,hk]
  dsimp [M] at hn
  unfold low at hR
  omega

private def tripledLow (x : ℕ) := 9 * low x % 16

private theorem low_triple (x : ℕ) : low (3*x) = tripledLow x := by
  unfold tripledLow low
  rw [mul_pow]
  simp [Nat.mul_mod]

private def fitsLift (a b c R : ℕ) : Prop :=
  tripledLow a + tripledLow b + 9*low c = R

private instance (a b c R : ℕ) : Decidable (fitsLift a b c R) := by
  unfold fitsLift; infer_instance

private theorem lifted (n R m : ℕ) (hr : R=11 ∨ R=19 ∨ R=91)
    (h : 9*m=16*n+R) (h5 : m%5=0 ∨ m%5=1 ∨ m%5=4) :
    ∃ i j k, n=A256587Centers.term i+A256587Centers.term j+9*A256587Centers.term k := by
  have hz : (m:ZMod 5)=0 ∨ (m:ZMod 5)=1 ∨ (m:ZMod 5)=4 := by
    rw [←ZMod.natCast_mod m 5]
    rcases h5 with e|e|e <;> rw [e] <;> decide
  have rr : R%8=3 := by rcases hr with e|e|e <;> rw [e]
  obtain ⟨a,b,c,hn,hm⟩ := natural_mixed m (by omega) hz
  have table : ∀ a b c : Fin 8, ∀ u : Fin 3,
      let R := [11,19,91][u.val]?.getD 0
      9*(low a+low b+low c)%16=R%16 → ¬(low a=low b ∧ low b=low c) →
      fitsLift a b c R ∨ fitsLift b c a R ∨ fitsLift c a b R := by decide +kernel
  obtain ⟨u,hr'⟩ : ∃ u : Fin 3, ([11,19,91][u.val]?.getD 0 : ℕ)=R := by
    rcases hr with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have red (t : ℕ) : low (t%8)=low t := by
    have hh := low_shift (t%8) (t/8)
    rw [Nat.mod_add_div] at hh
    exact hh.symm
  have e : 9*(low a+low b+low c)%16=R%16 := by
    have eq : 9*(a^2+b^2+c^2)%16=R%16 := by rw [hn]; omega
    simpa only [low,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using eq
  have tab := table ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨c%8,by omega⟩ u
  dsimp only at tab
  simp only [hr',fitsLift,tripledLow,red] at tab
  have fits (x y z : ℕ) (ht : fitsLift x y z R) : usable (3*x) (3*y) (3*z) R := by
    simpa [usable,low_triple,fitsLift] using ht
  have norm : (3*a)^2+(3*b)^2+(3*c)^2=16*n+R := by
    calc
      _ = 9*(a^2+b^2+c^2) := by ring
      _ = _ := by rw [hn,h]
  rcases tab e hm with eq|eq|eq
  · exact convert_floor norm (fits a b c eq) rr
  · exact convert_floor (by linarith only [norm] : (3*b)^2+(3*c)^2+(3*a)^2=16*n+R) (fits b c a eq) rr
  · exact convert_floor (by linarith only [norm] : (3*c)^2+(3*a)^2+(3*b)^2=16*n+R) (fits c a b eq) rr

theorem weight_nine_classes (n : ℕ)
    (hc : n%3=0 ∨ n%9=5 ∨ (n%9=1 ∧ (n%5=0 ∨ n%5=3 ∨ n%5=4))) :
    ∃ i j k, n=A256587Centers.term i+A256587Centers.term j+9*A256587Centers.term k := by
  rcases hc with h|h|⟨h,h'⟩
  · exact weight_nine n h
  · by_cases r : n%5≤2
    · have hx : n%5=0 ∨ n%5=1 ∨ n%5=2 := by omega
      exact lifted n 19 ((16*n+19)/9) (by decide) (by omega) (by omega)
    · have hx : n%5=3 ∨ n%5=4 := by omega
      exact lifted n 91 ((16*n+91)/9) (by decide) (by omega) (by omega)
  · exact lifted n 11 ((16*n+11)/9) (by decide) (by omega) (by omega)

#print axioms weight_nine_classes

#print axioms weight_nine
#print axioms unweighted
end A256587WeightNine
