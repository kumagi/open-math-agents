import Mathlib

/-! The compact Lucas certificate follows @kzwrx's implementation in
the merged proof arxiv-1804.07104.R1.H2.lean at 795c42f464. -/

namespace CunninghamPratt

def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | k+1, e =>
    if e=0 then 1%m else
    ((residue m a k (e/2))^2 * (if e%2=1 then a else 1))%m

theorem cast_residue (m a : ℕ) : ∀ k e, e<2^k →
    (residue m a k e : ZMod m) = (a : ZMod m)^e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e=0 := by simpa using he
    simp [residue,hz,ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e/2 < 2^k := by omega
    by_cases hz : e=0
    · simp [residue,hz,ZMod.natCast_mod]
    rw [residue,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ih _ hd,← pow_mul]
    by_cases h : e%2=1
    · rw [if_pos h,← pow_succ,show e/2*2+1=e by omega]
    · rw [if_neg h,Nat.cast_one,mul_one,show e/2*2=e by omega]

theorem certify (p a : ℕ) (fs : List ℕ) (hprod : fs.prod = p-1)
    (hfs : ∀ r ∈ fs, r.Prime) (hbound : p-1<2^128)
    (hmain : residue p a 128 (p-1)=1)
    (hparts : fs.all (fun q => decide (residue p a 128 ((p-1)/q)%p ≠ 1%p)) = true) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [← cast_residue _ _ _ _ hbound,hmain,Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r,hr,hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst r
    have nh := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply nh
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound),one,Nat.cast_one]

lemma eachCons {P : ℕ → Prop} {x : ℕ} {xs : List ℕ} (h : P x ∧ ∀ y ∈ xs, P y) :
    ∀ y ∈ x::xs, P y := List.forall_mem_cons.mpr h

end CunninghamPratt
