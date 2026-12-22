-- Credit: @kumagi
import OMAReductions.R_oeis_a296523_R1

/-!
On the exact residual domain of R1.H2, split existence from ruling out
singleton fibers. An actual singleton representation has a tail norm
of the form 2*s^2 or 2*p*s^2 with s supported on primes congruent to 3
modulo 4, and p prime congruent to 1 modulo 4.

The finite-fiber and two-witness arguments are adapted from the registered
parent R1 (PR #202420). The tail restriction is from the independent local
SevenForms development and uses Mathlib's sum-of-two-squares characterization
and two distinct signed compositions when the norm has enough split factors.
-/

namespace OMA.R_oeis_a296523_R1_H2_R2

open OMA.S_oeis_a296523

private theorem finiteP (N : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P N t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  have hf := Set.finite_Iic N
  apply (hf.prod (hf.prod (hf.prod hf))).subset
  rintro ⟨x,y,z,w⟩ h
  have he : x^2+y^2+z^2+w^2=N := h.1
  have hsq (v : ℕ) : v ≤ v^2 := by
    rw [pow_two]
    cases v with
    | zero => simp
    | succ n => simp
  change x ≤ N ∧ y ≤ N ∧ z ≤ N ∧ w ≤ N
  exact ⟨by have := hsq x; omega, by have := hsq y; omega,
    by have := hsq z; omega, by have := hsq w; omega⟩

private theorem two_reps {n : ℕ} {u v : ℕ × ℕ × ℕ × ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2)
    (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2) (hne : u ≠ v) : 2 ≤ a n := by
  rw [← Set.ncard_pair hne]
  apply Set.ncard_le_ncard _ (finiteP n)
  intro v hv'
  rcases Set.mem_insert_iff.mp hv' with rfl | hh
  · exact hu
  · have ev := Set.mem_singleton_iff.mp hh
    subst v
    exact hv

private theorem sort_squares (u v : ℕ) :
    (min u v)^2 + (max u v)^2 = u^2+v^2 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,add_comm]

private theorem plus_norm {A B d Z W : ℕ} (h : A^2+B^2=d^2) :
    (A*Z+B*W)^2 + ((B*Z : ℤ)-A*W).natAbs^2 = (d*Z)^2+(d*W)^2 := by
  have h' : (A:ℤ)^2+(B:ℤ)^2=(d:ℤ)^2 := by exact_mod_cast h
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs]
  calc
    ((A:ℤ)*Z+B*W)^2+(B*Z-A*W)^2 =
        ((A:ℤ)^2+(B:ℤ)^2)*((Z:ℤ)^2+W^2) := by ring
    _ = ((d:ℤ)*Z)^2+((d:ℤ)*W)^2 := by rw [h']; ring

private theorem minus_norm {A B d Z W : ℕ} (h : A^2+B^2=d^2) (hle : A*Z ≤ B*W) :
    (B*W-A*Z)^2 + (B*Z+A*W)^2 = (d*Z)^2+(d*W)^2 := by
  have h' : (A:ℤ)^2+(B:ℤ)^2=(d:ℤ)^2 := by exact_mod_cast h
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hle]
  calc
    ((B:ℤ)*W-A*Z)^2+(B*Z+A*W)^2 =
        ((A:ℤ)^2+(B:ℤ)^2)*((Z:ℤ)^2+W^2) := by ring
    _ = ((d:ℤ)*Z)^2+((d:ℤ)*W)^2 := by rw [h']; ring

/-- A positive Pythagorean rotation gives an explicit distinct sorted tail
whenever the old tail has both coordinates divisible by its hypotenuse. -/
private theorem distinct_tail_by_pythagorean {A B d Z W : ℕ}
    (hA : 0<A) (hAB : A<B) (hP : A^2+B^2=d^2) (hZW : Z≤W) (hW : 0<W) :
    ∃ u v : ℕ, u≤v ∧ u^2+v^2=(d*Z)^2+(d*W)^2 ∧ v≠d*W := by
  by_cases hlarge : d*W < A*Z+B*W
  · let u : ℕ := A*Z+B*W
    let v : ℕ := ((B*Z : ℤ)-A*W).natAbs
    refine ⟨min u v,max u v,min_le_max,?_,?_⟩
    · rw [sort_squares]
      exact plus_norm hP
    · exact ne_of_gt (hlarge.trans_le (le_max_left u v))
  · have hsmall : A*Z+B*W ≤ d*W := le_of_not_gt hlarge
    have hAZ : A*Z ≤ B*W :=
      (Nat.mul_le_mul_right Z hAB.le).trans (Nat.mul_le_mul_left B hZW)
    have hBd : B<d := by
      have hp : 0<A^2 := by positivity
      exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega)
    have hdAB : d<A+B := by
      have hp := Nat.mul_pos hA (hA.trans hAB)
      apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
      nlinarith
    have hconst : (A:ℤ)*d > (A:ℤ)^2-(B:ℤ)^2+B*d := by
      have hab : (A:ℤ)<B := by exact_mod_cast hAB
      have h₁ : 0<(B:ℤ)-A := by omega
      have h₂ : 0<(A:ℤ)+B-d := by omega
      nlinarith [mul_pos h₁ h₂]
    have hsmall' : (A:ℤ)*Z+B*W ≤ d*W := by exact_mod_cast hsmall
    have hmul := mul_le_mul_of_nonneg_left hsmall' (show (0:ℤ)≤B by positivity)
    have hpos : (0:ℤ)<W := by exact_mod_cast hW
    have hmul' := mul_lt_mul_of_pos_right hconst hpos
    have hvInt : (A:ℤ)*((B:ℤ)*Z+A*W)<A*(d*W) := by nlinarith
    have hvNat : A*(B*Z+A*W)<A*(d*W) := by exact_mod_cast hvInt
    have hv : B*Z+A*W<d*W := by
      by_contra! hz
      have hh := Nat.mul_le_mul_left A hz
      omega
    have hu : B*W-A*Z < d*W :=
      (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_right hBd hW)
    refine ⟨min (B*W-A*Z) (B*Z+A*W), max (B*W-A*Z) (B*Z+A*W), min_le_max,?_,?_⟩
    · rw [sort_squares]
      exact minus_norm hP hAZ
    · exact ne_of_lt (max_lt hu hv)

private theorem same_head_at_least_two {n x y A B d Z W : ℕ}
    (hA : 0<A) (hAB : A<B) (hP : A^2+B^2=d^2) (hZW : Z≤W) (hW : 0<W)
    (hold : P n x y (d*Z) (d*W)) : 2 ≤ a n := by
  obtain ⟨u,v,huv,he,hne⟩ := distinct_tail_by_pythagorean hA hAB hP hZW hW
  have hu : P n x y u v := by
    refine ⟨?_, hold.2.1, huv, hold.2.2.2⟩
    have h := hold.1
    omega
  exact two_reps (u := (x,y,u,v)) (v := (x,y,d*Z,d*W)) hu hold
    (fun hh => hne (congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) hh))

/-- A split prime is the hypotenuse of an integral Pythagorean
triple with both legs positive and unequal. -/
private theorem split_prime_hypotenuse {p : ℕ} (hp : p.Prime) (h4 : p%4=1) :
    ∃ A B : ℕ, 0 < A ∧ A < B ∧ A^2+B^2=p^2 := by
  have ha : ∃ a b : ℕ, p=a^2+b^2 := (Nat.eq_sq_add_sq_iff).mpr (by
    intro q hq hq4
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases (Nat.dvd_prime hp).mp hqd with he|he
    · exact False.elim (hqp.ne_one he)
    · omega)
  obtain ⟨a,b,hab,hba⟩ : ∃ a b : ℕ, p=a^2+b^2 ∧ b≤a := by
    obtain ⟨a,b,h⟩ := ha
    rcases le_total b a with hh|hh
    · exact ⟨a,b,h,hh⟩
    · exact ⟨b,a,by simpa [add_comm] using h,hh⟩
  have hb : 0 < b := by
    by_contra! hg
    have hb0 : b=0 := by omega
    have ha₀ : p=a^2 := by simpa [hb0] using hab
    exact (Nat.Prime.not_prime_pow (by decide : 2≤(2:ℕ))) (ha₀ ▸ hp)
  have hlt : b < a := by
    by_contra! he
    have hs : a=b := by omega
    have hev : p%2=0 := by rw [hab,hs]; omega
    omega
  have hsq : b^2≤a^2 := Nat.pow_le_pow_left hlt.le 2
  let c := a^2-b^2
  let d := 2*a*b
  have hc : 0 < c := by
    dsimp [c]
    have hh : b^2 < a^2 := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mpr hlt
    omega
  have hd : 0 < d := by
    have ha' : 0 < a := by omega
    dsimp [d]; positivity
  have he : c^2+d^2=p^2 := by
    apply Int.ofNat_inj.mp
    have hh : (p:ℤ)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast hab
    dsimp [c,d]
    push_cast [Int.ofNat_sub hsq]
    rw [hh]
    ring
  have hneq : c≠d := by
    intro he'
    have hn : p^2%2=1 := by rw [Nat.pow_mod,show p%2=1 by omega]
    rw [←he,he'] at hn
    omega
  rcases lt_or_gt_of_ne hneq with hcd|hdc
  · exact ⟨c,d,hc,hcd,he⟩
  · exact ⟨d,c,hd,hdc,by simpa [add_comm] using he⟩
/-- Removing a split prime from a represented norm preserves
representability. Only the exponents of inert primes are relevant. -/
private theorem remove_split_prime {p S : ℕ} (hp : p.Prime) (h4 : p%4=1) (hS : 0 < S)
    (h : ∃ x y : ℕ, p*S=x^2+y^2) : ∃ x y : ℕ, S=x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hq4
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hne : q ≠ p := by intro he; subst q; omega
  have hnot : ¬q ∣ p := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hd)
  have hqpn : q ∣ p*S := hqd.trans (dvd_mul_left S p)
  have hmem : q ∈ (p*S).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp,hqpn,(Nat.mul_pos hp.pos hS).ne'⟩
  have he := (Nat.eq_sq_add_sq_iff.mp h) q hmem hq4
  have : Fact q.Prime := ⟨hqp⟩
  have hv : padicValNat q p=0 := padicValNat.eq_zero_of_not_dvd hnot
  rw [padicValNat.mul hp.ne_zero hS.ne',hv,zero_add] at he
  exact he

private theorem split_square_rescue {n x y z w p S : ℕ} (hP : P n x y z w)
    (hp : p.Prime) (h4 : p%4=1) (hS : 0 < S) (hN : z^2+w^2=p^2*S) :
    2 ≤ a n := by
  have h1 : ∃ a b : ℕ, p*(p*S)=a^2+b^2 := ⟨z,w,by rw [hN]; ring⟩
  have h2 := remove_split_prime hp h4 (Nat.mul_pos hp.pos hS) h1
  obtain ⟨u,v,hN'⟩ := remove_split_prime hp h4 hS h2
  let Z := min u v
  let W := max u v
  have hNorm : Z^2+W^2=S := by
    dsimp [Z,W]
    rw [sort_squares]
    exact hN'.symm
  have hW : 0 < W := by
    by_contra! hw
    have hZ : Z≤W := min_le_max
    have he : W=0 ∧ Z=0 := by omega
    rw [he.1,he.2] at hNorm
    norm_num at hNorm
    omega
  have hE : (p*Z)^2+(p*W)^2=z^2+w^2 := by
    rw [hN,←hNorm]
    ring
  have hRa : P n x y (p*Z) (p*W) := by
    refine ⟨?_,hP.2.1,Nat.mul_le_mul_left p min_le_max,hP.2.2.2⟩
    have h := hP.1
    omega
  obtain ⟨U,V,hU,hUV,hyp⟩ := split_prime_hypotenuse hp h4
  exact same_head_at_least_two hU hUV hyp min_le_max hW hRa

private theorem split_prime_pair {p : ℕ} (hp : p.Prime) (h4 : p%4=1) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a^2+b^2=p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,h⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have he : (min u v)^2+(max u v)^2=p := by
    rw [sort_squares]
    exact h
  have hmin : 0 < min u v := by
    by_contra! hzero
    have hZ : min u v=0 := by omega
    rw [hZ] at he
    have hpw : (max u v)^2=p := by simpa using he
    exact (Nat.Prime.not_prime_pow (by decide : 2≤(2:ℕ))) (hpw.symm ▸ hp)
  have hneq : min u v < max u v := by
    by_contra! hn
    have hh : min u v=max u v := (min_le_max.trans_eq rfl).antisymm hn
    rw [hh] at he
    omega
  exact ⟨min u v,max u v,hmin,hneq,he⟩

/-- Positive unequal square representations of both factors give
two different sorted tails of their product. -/
private theorem compose_two {n x y z w p S a b c d : ℕ} (hP : P n x y z w)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d)
    (hp : a^2+b^2=p) (hS : c^2+d^2=S) (he : z^2+w^2=p*S) : 2 ≤ OMA.S_oeis_a296523.a n := by
  let U := a*c+b*d
  let V := (((b:ℤ)*c)-(a:ℤ)*d).natAbs
  let R := b*c+a*d
  let T := (((a:ℤ)*c)-(b:ℤ)*d).natAbs
  have h1 : U^2+V^2=z^2+w^2 := by
    apply Int.ofNat_inj.mp
    dsimp [U,V]
    push_cast
    rw [sq_abs]
    have hp' : (a:ℤ)^2+(b:ℤ)^2=(p:ℤ) := by exact_mod_cast hp
    have hs' : (c:ℤ)^2+(d:ℤ)^2=(S:ℤ) := by exact_mod_cast hS
    have he' : (z:ℤ)^2+(w:ℤ)^2=(p:ℤ)*(S:ℤ) := by exact_mod_cast he
    calc
      _ = ((a:ℤ)^2+b^2)*((c:ℤ)^2+d^2) := by ring
      _ = _ := by rw [hp',hs',he']
  have h2 : R^2+T^2=z^2+w^2 := by
    apply Int.ofNat_inj.mp
    dsimp [R,T]
    push_cast
    rw [sq_abs]
    have hp' : (a:ℤ)^2+(b:ℤ)^2=(p:ℤ) := by exact_mod_cast hp
    have hs' : (c:ℤ)^2+(d:ℤ)^2=(S:ℤ) := by exact_mod_cast hS
    have he' : (z:ℤ)^2+(w:ℤ)^2=(p:ℤ)*(S:ℤ) := by exact_mod_cast he
    calc
      _ = ((a:ℤ)^2+b^2)*((c:ℤ)^2+d^2) := by ring
      _ = _ := by rw [hp',hs',he']
  have hR : R < U := by
    dsimp [R,U]
    have hp' : 0<(b:ℤ)-(a:ℤ) := by omega
    have hs' : 0<(d:ℤ)-(c:ℤ) := by omega
    have he' : (b:ℤ)*(c:ℤ)+(a:ℤ)*(d:ℤ)<(a:ℤ)*(c:ℤ)+(b:ℤ)*(d:ℤ) := by
      nlinarith only [mul_pos hp' hs']
    exact_mod_cast he'
  have hT : T < U := by
    dsimp [T,U]
    have ha' : 0 < (a:ℤ)*(c:ℤ) := mul_pos (by omega) (by omega)
    have hb' : 0 < (b:ℤ)*(d:ℤ) := mul_pos (by omega) (by omega)
    have hi : |(a:ℤ)*(c:ℤ)-(b:ℤ)*(d:ℤ)|<(a:ℤ)*(c:ℤ)+(b:ℤ)*(d:ℤ) := by
      apply abs_lt.mpr
      constructor <;> linarith only [ha',hb']
    apply Int.ofNat_lt.mp
    push_cast
    exact hi
  have hne : (min U V,max U V) ≠ (min R T,max R T) :=
    fun hh => (ne_of_gt ((max_lt hR hT).trans_le (le_max_left U V))) (congrArg Prod.snd hh)
  have hU : P n x y (min U V) (max U V) := by
    refine ⟨?_, hP.2.1, min_le_max, hP.2.2.2⟩
    have H := hP.1
    have HH := sort_squares U V
    omega
  have hR' : P n x y (min R T) (max R T) := by
    refine ⟨?_, hP.2.1, min_le_max, hP.2.2.2⟩
    have H := hP.1
    have HH := sort_squares R T
    omega
  exact two_reps (u := (x,y,min U V,max U V)) (v := (x,y,min R T,max R T)) hU hR'
    (fun hh => hne (congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2) hh))

private theorem split_prime_nondegenerate {n x y z w p S : ℕ} (hP : P n x y z w)
    (hp : p.Prime) (h4 : p%4=1) (hs : S%4=2) (hn : z^2+w^2=p*S)
    (hNotDiag : ∀ u : ℕ, S ≠ 2*u^2) : 2 ≤ a n := by
  have hpS : 0 < S := by omega
  obtain ⟨A,B,hA,hAB,hP'⟩ := split_prime_pair hp h4
  obtain ⟨u,v,he⟩ := remove_split_prime hp h4 hpS ⟨z,w,hn.symm⟩
  let c := min u v
  let d := max u v
  have hd : c≤d := min_le_max
  have hs' : c^2+d^2=S := by
    dsimp [c,d]
    rw [sort_squares]
    exact he.symm
  have hc : 0 < c := by
    by_contra! h
    have hzero : c=0 := by omega
    rw [hzero] at hs'
    have hmod : d^2%4=2 := by simpa using congrArg (·%4) hs' |>.trans hs
    rw [Nat.pow_mod] at hmod
    have h4' : d%4<4 := Nat.mod_lt _ (by decide)
    interval_cases em : d%4 <;> norm_num [em] at hmod
  have hlt : c<d := by
    by_contra! h
    have hEq : c=d := by omega
    exact hNotDiag d (by rw [hEq] at hs'; omega)
  exact compose_two hP hA hAB hc hlt hP' hs' hn


/-- An odd prime occurring to exponent one in the quotient prevents
the remaining core from being twice a square. -/
private theorem second_odd_prime_rescue {n x y z w p q S : ℕ} (hP : P n x y z w)
    (hp : p.Prime) (h4 : p%4=1) (hq : q.Prime) (hq2 : 2 < q)
    (hResid : (z^2+w^2)%4=2) (hN : z^2+w^2=p*S)
    (hqd : q∣S) (hqOdd : ¬q^2 ∣ S) : 2 ≤ a n := by
  have hS : S%4=2 := by
    rw [hN,Nat.mul_mod p S 4,h4,one_mul,Nat.mod_mod] at hResid
    exact hResid
  apply split_prime_nondegenerate hP hp h4 hS hN
  intro u hu
  have hd : q ∣ 2*u^2 := hu ▸ hqd
  have hqno : ¬ q ∣ 2 :=
    fun h => (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) h)
  have hd' := (hq.dvd_mul.mp hd).resolve_left hqno
  have huDiv : q∣u := hq.dvd_of_dvd_pow hd'
  obtain ⟨k,hk⟩ := huDiv
  apply hqOdd
  refine ⟨2*k^2,?_⟩
  rw [hu,hk]
  ring

/-- At any head with residual 2 mod 4, uniqueness leaves at most
one split prime in the residual, with exponent only one. -/
private theorem one_forces_split_support {n x y z w : ℕ} (hP : P n x y z w)
    (hR : (z^2+w^2)%4=2) (hone : a n=1) :
    (∀ p : ℕ, p.Prime → p%4=1 → ¬p^2∣z^2+w^2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p%4=1 → q%4=1 →
      p∣z^2+w^2 → q∣z^2+w^2 → p=q) := by
  have sq_excl : ∀ p : ℕ, p.Prime → p%4=1 → ¬p^2∣z^2+w^2 := by
    intro p hp hp4 hd
    obtain ⟨S,hS⟩ := hd
    have hsP : 0 < S := by
      by_contra! hn
      have hz : S=0 := by omega
      rw [hz,mul_zero] at hS
      rw [hS] at hR
      norm_num at hR
    have hh := split_square_rescue hP hp hp4 hsP hS
    omega
  refine ⟨sq_excl,?_⟩
  intro p q hp hq hp4 hq4 hdq hdp
  by_contra hn
  obtain ⟨S,hS⟩ := hdq
  have hd : q ∣ p*S := hS ▸ hdp
  have hqn : ¬ q∣p := fun h => hn ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hqD := (hq.dvd_mul.mp hd).resolve_left hqn
  have hqNot : ¬q^2∣S := by
    intro h
    apply sq_excl q hq hq4
    exact hS.symm ▸ h.trans (dvd_mul_left S p)
  have hqB : 2 < q := by have hh := hq.two_le; omega
  have hh := second_odd_prime_rescue hP hp hp4 hq hqB hR hS hqD hqNot
  omega


/-! The following practical-even and modulo-eight arithmetic is reused
from OMAMixedResidue's verified seven_gate, with just the tail conclusion. -/
/-- A practical number must cover each target no larger than itself
using only positive divisors no larger than that target. -/
private theorem small_cover_bound {q k : ℕ} (h : Practical q) (hk : k≤q)
    (T : Finset ℕ) (hT : ∀ d, d∣q → 0<d → d≤k → d∈T) : k≤T.sum id := by
  have hself : q≤q.divisors.sum id :=
    Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl,h.1.ne'⟩)
  obtain ⟨S,hS,hs⟩ := h.2 k (hk.trans hself)
  change S.sum id=k at hs
  have hsub : S⊆T := by
    intro d hd
    have hdvd : d∣q := (Nat.mem_divisors.mp (hS hd)).1
    have hdpos : 0<d := Nat.pos_of_dvd_of_pos hdvd h.1
    have hds : d≤S.sum id :=
      Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hd
    exact hT d hdvd hdpos (hds.trans_eq hs)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=id)
      (fun _ _ _ => Nat.zero_le _)
  rw [← hs]
  exact hh

private theorem practical_even {q : ℕ} (h : Practical q) (hq : 2≤q) : q%2=0 := by
  by_contra hne
  have hh := small_cover_bound h hq ({1}:Finset ℕ) (by
    intro d hd hp hb
    have h₀ : ¬2∣q := fun h₂ => hne (Nat.mod_eq_zero_of_dvd h₂)
    have h₁ : d=1 := by
      by_contra h₁
      have he : d=2 := by omega
      exact h₀ (he ▸ hd)
    simp [h₁])
  norm_num at hh

private theorem square_eight (u : ℕ) :
    (u%2=1 ∧ u^2%8=1) ∨ (u%4=0 ∧ u^2%8=0) ∨ (u%4=2 ∧ u^2%8=4) := by
  have hh : u%8=0 ∨ u%8=1 ∨ u%8=2 ∨ u%8=3 ∨ u%8=4 ∨ u%8=5 ∨ u%8=6 ∨ u%8=7 := by omega
  rcases hh with h|h|h|h|h|h|h|h <;> rw [Nat.pow_mod,h] <;>
    norm_num <;> omega


private theorem actual_seven_tail_phase {n x y z w : ℕ} (hP : P n x y z w) (hn : n%8=7) :
    (z^2+w^2)%4=2 := by
  have hs := hP.1
  have hx := hP.2.1
  obtain ⟨q,hp,hb⟩ := hP.2.2.2
  have hqx : 8≤q := by
    by_contra! h
    have hx1 : 0<x^2 := by positivity
    have hq7 : q≤7 := by omega
    have hsmall := Nat.pow_le_pow_left hq7 2
    norm_num at hsmall
    omega
  have hqe := practical_even hp (by omega : 2≤q)
  have hye : y%2=0 := by
    rcases square_eight y with hy|hy|hy <;>
      rcases square_eight q with hq|hq|hq <;> omega
  have ht : z^2%8=1 ∧ w^2%8=1 := by
    rcases square_eight x with hx|hx|hx <;>
      rcases square_eight y with hy|hy|hy <;>
      rcases square_eight z with hz|hz|hz <;>
      rcases square_eight w with hw|hw|hw <;> omega
  have hz4 : z^2%4=1 := by
    rw [←Nat.mod_mod_of_dvd (z^2) (by decide : 4∣8),ht.1]
  have hw4 : w^2%4=1 := by
    rw [←Nat.mod_mod_of_dvd (w^2) (by decide : 4∣8),ht.2]
  omega

private theorem one_seven_forces_split_support {n x y z w : ℕ} (hP : P n x y z w)
    (hn : n%8=7) (hone : a n=1) :
    (∀ p : ℕ, p.Prime → p%4=1 → ¬p^2∣z^2+w^2) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p%4=1 → q%4=1 →
      p∣z^2+w^2 → q∣z^2+w^2 → p=q) :=
  one_forces_split_support hP (actual_seven_tail_phase hP hn) hone

private theorem odd_square4 {s : ℕ} (h : s%2=1) : s^2%4=1 := by
  have hs : s%4<4 := Nat.mod_lt _ (by decide)
  have hp : (s%4)%2=1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣4)]
  rw [Nat.pow_mod]
  interval_cases hS : s%4
  all_goals norm_num [hS] at hp
  all_goals norm_num [hS]

/-- Exact shapes up to the *necessary* restriction from uniqueness,
for any actual head, not only ray heads. -/
private theorem one_seven_tail_forms {n x y z w : ℕ} (hP : P n x y z w)
    (hn : n%8=7) (hone : a n=1) :
    (∃ s : ℕ, (0 < s ∧ ∀ q : ℕ, q.Prime → q ∣ s → q%4=3) ∧ z^2+w^2=2*s^2) ∨
      ∃ s p : ℕ, (0 < s ∧ ∀ q : ℕ, q.Prime → q ∣ s → q%4=3) ∧ p.Prime ∧ p%4=1 ∧ z^2+w^2=2*p*s^2 := by
  let R := z^2+w^2
  have hR : R%4=2 := actual_seven_tail_phase hP hn
  have hRpos : 0 < R := by omega
  obtain ⟨hNoSq,hOne⟩ := one_seven_forces_split_support hP hn hone
  obtain ⟨s,b,hEq,hNeg⟩ := (Nat.eq_sq_add_sq_iff_eq_sq_mul).mp
    (show ∃ u v : ℕ, R=u^2+v^2 from ⟨z,w,rfl⟩)
  have hs : 0 < s := by
    by_contra! h
    have hz : s=0 := by omega
    rw [hz] at hEq
    simp at hEq
    omega
  have hb : 0 < b := by
    by_contra! h
    have hz : b=0 := by omega
    rw [hz,mul_zero] at hEq
    omega
  have hsOdd : s%2=1 := by
    by_contra hn
    have hd : 2∣s := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨c,he⟩ := hd
    have hdiv : 4∣R := by
      refine ⟨c^2*b,?_⟩
      rw [hEq,he]
      ring
    have hbad := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have hb4 : b%4=2 := by
    rw [hEq,Nat.mul_mod (s^2) b 4,odd_square4 hsOdd,one_mul,Nat.mod_mod] at hR
    exact hR
  have hCore : (0 < s ∧ ∀ q : ℕ, q.Prime → q ∣ s → q%4=3) := by
    refine ⟨hs,?_⟩
    intro p hp hd
    have hp2 : p≠2 := by
      intro he
      have hBad := Nat.mod_eq_zero_of_dvd (he ▸ hd : 2∣s)
      omega
    have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hCases : p%4=1 ∨ p%4=3 := by omega
    rcases hCases with hp4|hp4
    · exfalso
      apply hNoSq p hp hp4
      change p^2∣R
      rw [hEq]
      exact (pow_dvd_pow_of_dvd hd 2).trans (dvd_mul_right (s^2) b)
    · exact hp4
  let c := b/2
  have hbEq : b=2*c := by dsimp [c]; omega
  have hc : 0 < c := by omega
  have hcOdd : c%2=1 := by omega
  have splitC (p : ℕ) (hp : p.Prime) (hpd : p∣c) : p%4=1 ∧ p∣R := by
    have hp2 : p≠2 := by
      intro he
      have hBad := Nat.mod_eq_zero_of_dvd (he ▸ hpd : 2∣c)
      omega
    have hpO := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hpb : p∣b := hpd.trans (hbEq ▸ dvd_mul_left c 2)
    have hmem : p∈b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpb,hb.ne'⟩
    have hNot := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hNeg
    refine ⟨by omega,?_⟩
    rw [hEq]
    exact hpb.trans (dvd_mul_left b (s^2))
  by_cases hc1 : c=1
  · left
    refine ⟨s,hCore,?_⟩
    change R=2*s^2
    rw [hEq,hbEq,hc1]
    ring
  · right
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hc1
    obtain ⟨p4,pR⟩ := splitC p hp hpd
    have hcp : c=p := by
      by_contra hne
      obtain ⟨d,hd⟩ := hpd
      have hd1 : d≠1 := by
        intro ho
        apply hne
        simpa [ho] using hd
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hd1
      have hqc : q∣c := hqd.trans (hd ▸ dvd_mul_left d p)
      obtain ⟨q4,qR⟩ := splitC q hq hqc
      have he : p=q := hOne p q hp hq p4 q4 pR qR
      subst q
      have hsquare : p^2∣c := by
        rw [hd,pow_two]
        exact Nat.mul_dvd_mul_left p hqd
      have hSqR : p^2∣R := by
        rw [hEq,hbEq]
        exact (hsquare.trans (dvd_mul_left c 2)).trans (dvd_mul_left (2*c) (s^2))
      exact hNoSq p hp p4 hSqR
    refine ⟨s,p,hCore,hp,p4,?_⟩
    change R=2*p*s^2
    rw [hEq,hbEq,hcp]
    ring


/-- Existence on the exact residual domain. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 = 7 →
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
  (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬ s^2 ∣ n) →
  0 < a n

/-- A representation with a twice-square tail does not give a singleton fiber. -/
def H2 : Prop := ∀ n x y z w s : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 = 7 →
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
  (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬ s^2 ∣ n) →
  P n x y z w → 0 < s → (∀ q : ℕ, q.Prime → q ∣ s → q % 4 = 3) →
  z^2+w^2=2*s^2 → a n ≠ 1

/-- A representation with a twice-prime-square tail does not give a singleton fiber. -/
def H3 : Prop := ∀ n x y z w s p : ℕ, 0 < n → ¬ 4 ∣ n → n % 8 = 7 →
  n ∉ ({1,2,3,7,47,15,23,31,39,71,87,111,119,159,191,311} : Finset ℕ) →
  (∀ s : ℕ, 2 ≤ s → s ≤ 40 → ¬ s^2 ∣ n) →
  P n x y z w → 0 < s → (∀ q : ℕ, q.Prime → q ∣ s → q % 4 = 3) →
  p.Prime → p % 4 = 1 → z^2+w^2=2*p*s^2 → a n ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a296523_R1.H2 := by
  intro exist pure split n hn h4 h8 hE hsmall
  have hpos := exist n hn h4 h8 hE hsmall
  by_contra! hlt
  have hone : a n = 1 := by omega
  have hcard : ({t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} : Set _).ncard ≠ 0 := by
    change a n ≠ 0
    omega
  obtain ⟨⟨x,y,z,w⟩,hP⟩ := Set.nonempty_of_ncard_ne_zero hcard
  change P n x y z w at hP
  rcases one_seven_tail_forms hP h8 hone with ⟨s,⟨hs,hcore⟩,he⟩|⟨s,p,⟨hs,hcore⟩,hp,hp4,he⟩
  · exact pure n x y z w s hn h4 h8 hE hsmall hP hs hcore he hone
  · exact split n x y z w s p hn h4 h8 hE hsmall hP hs hcore hp hp4 he hone

end OMA.R_oeis_a296523_R1_H2_R2
