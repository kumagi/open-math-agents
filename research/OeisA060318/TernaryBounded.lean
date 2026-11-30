import TernaryDensity

/-! A kernel-checkable bounded checker using exact modular powering and period lifting. -/

namespace A060318

open Finset

/-- Exponentiation by squaring with sufficient fuel for all binary digits of e. -/
def modPower (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | fuel+1, a, e =>
    if e = 0 then 1 % q else
      let t := modPower q fuel (a*a%q) (e/2)
      if e%2 = 0 then t else a*t%q

theorem modPower_eq (q f a e : ℕ) (he : e < 2^f) :
    modPower q f a e = a^e % q := by
  induction f generalizing a e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, modPower]
  | succ f ih =>
    rw [modPower]
    split
    · rename_i he0
      simp [he0]
    · have he' : e/2 < 2^f := by
        apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
        simpa only [pow_succ] using he
      rw [ih _ _ he']
      have hsq := (Nat.mod_modEq (a*a) q).pow (e/2)
      change (a*a%q)^(e/2)%q = (a*a)^(e/2)%q at hsq
      rw [hsq, ← pow_two, ← pow_mul]
      split
      · rename_i hp
        rw [show 2*(e/2) = e by omega]
      · rename_i hp
        have heq : e = 1+2*(e/2) := by omega
        rw [Nat.mul_mod a, Nat.mod_mod]
        conv_rhs => rw [heq, pow_add, pow_one, Nat.mul_mod]

private theorem shiftedMod_eq (fuel w n : ℕ) (hn : n < 2^fuel) (hw : 0 < w) :
    modPower (3^w) fuel 2 n - 1 = ((2 : ℕ)^n-1)%3^w := by
  have hv : 0 < (2 : ℕ)^n%3^w := by
    by_contra! h
    have h' : 3^w ∣ (2 : ℕ)^n := Nat.dvd_of_mod_eq_zero (by omega)
    have hd : 3 ∣ (2 : ℕ)^n := (dvd_pow_self _ (by omega : w ≠ 0)).trans h'
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)
  have h := (Nat.mod_modEq ((2 : ℕ)^n) (3^w)).sub hv
    (Nat.succ_le_of_lt (by positivity)) (Nat.ModEq.refl 1)
  change (((2 : ℕ)^n%3^w)-1)%3^w = ((2 : ℕ)^n-1)%3^w at h
  have hlt := Nat.mod_lt ((2 : ℕ)^n) (show 0 < 3^w by positivity)
  rw [Nat.mod_eq_of_lt (by omega : (2 : ℕ)^n%3^w-1 < 3^w)] at h
  rw [modPower_eq _ _ _ _ hn, h]

private theorem digit_of_mod (v w i : ℕ) (hi : i < w) :
    ((v%3^w)/3^i)%3 = (v/3^i)%3 := by
  have hdvd : (3 : ℕ)^(i+1) ∣ 3^w := Nat.pow_dvd_pow _ (by omega)
  have h := Nat.mod_mod_of_dvd v hdvd
  rw [pow_succ] at h
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun v : ℕ => v/3^i) h

/-- Compute a single ternary digit without constructing the full shifted power. -/
def digitAt (fuel i n : ℕ) : ℕ :=
  ((modPower (3^(i+1)) fuel 2 n - 1)/3^i)%3

theorem digitAt_eq (fuel i n : ℕ) (hn : n < 2^fuel) :
    digitAt fuel i n = digit i n := by
  unfold digitAt digit
  rw [shiftedMod_eq _ _ _ hn (by omega), digit_of_mod _ _ _ (by omega)]

private def noTwo : ℕ → ℕ → Bool
  | 0, _ => true
  | w+1, v => (v%3 != 2) && noTwo w (v/3)

private theorem noTwo_of_digits (w v : ℕ) (h : ∀ i < w, (v/3^i)%3 ≠ 2) :
    noTwo w v = true := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    have h0 : v%3 ≠ 2 := by simpa using h 0 (by omega)
    simp only [noTwo, Bool.and_eq_true]
    refine ⟨by simpa using h0, ih _ ?_⟩
    intro i hi
    simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using h (i+1) (by omega)

def known (n : ℕ) : Bool := [0,1,2,5,8].contains n

private def finish (fuel width r : ℕ) : Bool :=
  known r || !(noTwo width (modPower (3^width) fuel 2 r - 1))

/-- Check each node of the residue tree using only modular arithmetic. -/
def traverse (bound fuel width : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, r => finish fuel width r
  | d+1, k, r =>
    [0,1,2].all fun j =>
      let n := r+j*(2*3^k)
      decide (bound < n) || digitAt fuel (k+1) n == 2 ||
        traverse bound fuel width d (k+1) n

private theorem traverse_sound (bound fuel width d k n : ℕ)
    (hbound : bound < 2^fuel) (hwidth : 0 < width)
    (hsize : bound < 2*3^(k+d)) (hn : n ≤ bound)
    (hmiss : 2 ∉ Nat.digits 3 (2^n-1))
    (hcheck : traverse bound fuel width d k (n%(2*3^k)) = true) :
    known n = true := by
  induction d generalizing k with
  | zero =>
    simp only [Nat.add_zero] at hsize
    rw [Nat.mod_eq_of_lt (hn.trans_lt hsize)] at hcheck
    have hsmall := hn.trans_lt hbound
    have hno : noTwo width (modPower (3^width) fuel 2 n - 1) = true := by
      apply noTwo_of_digits
      intro i hi
      rw [shiftedMod_eq _ _ _ hsmall hwidth, digit_of_mod _ _ _ hi]
      exact (all_digits_iff n).mpr hmiss i
    simpa only [traverse, finish, hno, Bool.not_true, Bool.or_false] using hcheck
  | succ d ih =>
    let P := 2*3^k
    let R := 2*3^(k+1)
    let child := n%R
    let j := child/P
    have hP : 0 < P := by dsimp [P]; positivity
    have hR : R = P*3 := by dsimp [P,R]; rw [pow_succ]; ring
    have hdiv : P ∣ R := ⟨3,hR⟩
    have hj : j < 3 := by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      rw [Nat.mul_comm 3, ← hR]
      exact Nat.mod_lt _ (by rw [hR]; positivity)
    have hchild : n%P+j*P = child := by
      rw [← Nat.mod_mod_of_dvd n hdiv]
      simpa [j, child, Nat.mul_comm] using Nat.mod_add_div child P
    have hchosen : j ∈ ([0,1,2] : List ℕ) := by interval_cases j <;> decide
    rw [traverse] at hcheck
    have hc := List.all_eq_true.mp hcheck j hchosen
    change (decide (bound < n%P+j*P) ||
      digitAt fuel (k+1) (n%P+j*P) == 2 ||
      traverse bound fuel width d (k+1) (n%P+j*P)) = true at hc
    rw [hchild] at hc
    have hle : child ≤ bound := (Nat.mod_le _ _).trans hn
    have hdigit : digitAt fuel (k+1) child ≠ 2 := by
      rw [digitAt_eq _ _ _ (hle.trans_lt hbound)]
      exact (good_mod (k+1) n).mpr (fun i _ => (all_digits_iff n).mpr hmiss i) _ (by omega)
    have hnext : traverse bound fuel width d (k+1) child = true := by
      simpa [show ¬ bound < child by omega, hdigit] using hc
    exact ih (k+1) (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hsize) hnext

/-- Start with the even and odd residue classes modulo two. -/
def certified (bound fuel width depth : ℕ) : Bool :=
  traverse bound fuel width depth 0 0 && traverse bound fuel width depth 0 1

theorem certified_sound (bound fuel width depth n : ℕ)
    (hf : bound < 2^fuel) (hw : 0 < width) (hd : bound < 2*3^depth)
    (h : certified bound fuel width depth = true) (hn : n ≤ bound)
    (hm : 2 ∉ Nat.digits 3 (2^n-1)) : known n = true := by
  apply traverse_sound bound fuel width depth 0 n hf hw (by simpa using hd) hn hm
  simp only [certified, Bool.and_eq_true] at h
  have hlt : n%(2*3^0) < 2 := by simpa using Nat.mod_lt n (show 0 < 2 by decide)
  obtain he | he : n%(2*3^0)=0 ∨ n%(2*3^0)=1 := by omega
  · simpa only [he] using h.1
  · simpa only [he] using h.2

/-- The same residue tree, carrying powers of two modulo 3^width between nodes. -/
def traverseFast (bound width : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, r, v, _ => known r || !(noTwo width (v-1))
  | d+1, k, r, v, step =>
    let q := 3^width
    let period := 2*3^k
    let nextStep := step^3%q
    [0,1,2].all fun j =>
      let n := r+j*period
      let v' := v*step^j%q
      decide (bound < n) || ((v'-1)/3^(k+1))%3 == 2 ||
        traverseFast bound width d (k+1) n v' nextStep

private theorem traverseFast_eq (bound fuel width d k r : ℕ)
    (hbound : bound < 2^fuel) (hwidth : k+d < width) (hr : r < 2^fuel) :
    traverseFast bound width d k r (2^r%3^width) (2^(2*3^k)%3^width) =
      traverse bound fuel width d k r := by
  induction d generalizing k r with
  | zero => simp only [traverseFast, traverse, finish, modPower_eq _ _ _ _ hr]
  | succ d ih =>
    rw [traverseFast, traverse]
    congr 1
    funext j
    dsimp only
    let P : ℕ := 2*3^k
    let Q : ℕ := 3^width
    let n := r+j*P
    change (decide (bound < n) || (((2^r%Q*(2^P%Q)^j%Q)-1)/3^(k+1))%3 == 2 ||
      traverseFast bound width d (k+1) n (2^r%Q*(2^P%Q)^j%Q) ((2^P%Q)^3%Q)) =
      (decide (bound < n) || digitAt fuel (k+1) n == 2 ||
        traverse bound fuel width d (k+1) n)
    by_cases hn : bound < n
    · simp [hn]
    · have hnf : n < 2^fuel := (Nat.le_of_not_gt hn).trans_lt hbound
      have hv : 2^r%Q*(2^P%Q)^j%Q = (2 : ℕ)^n%Q := by
        have hs := (Nat.mod_modEq (2^r) Q).mul ((Nat.mod_modEq (2^P) Q).pow j)
        show _ = 2^n%Q
        change 2^r%Q*(2^P%Q)^j%Q = ((2 : ℕ)^r*(2^P)^j)%Q at hs
        simpa only [n, pow_add, Nat.mul_comm j, pow_mul] using hs
      have ht : (2^P%Q)^3%Q = (2 : ℕ)^(2*3^(k+1))%Q := by
        have hs := (Nat.mod_modEq (2^P) Q).pow 3
        change (2^P%Q)^3%Q = ((2 : ℕ)^P)^3%Q at hs
        rw [← pow_mul] at hs
        simpa only [P, pow_succ (3 : ℕ) k, Nat.mul_assoc] using hs
      have hwd : k+1+d < width := by omega
      have hd : (((2^n%Q)-1)/3^(k+1))%3 = digitAt fuel (k+1) n := by
        rw [digitAt_eq _ _ _ hnf]
        change (((2^n%3^width)-1)/3^(k+1))%3 = digit (k+1) n
        rw [← modPower_eq (3^width) _ _ _ hnf,
          shiftedMod_eq _ _ _ hnf (by omega), digit_of_mod _ _ _ (by omega)]
        rfl
      rw [hv, ht, hd, ih (k+1) n hwd hnf]

/-- Run the incremental checker from the two residue classes modulo two. -/
def certifiedFast (bound width depth : ℕ) : Bool :=
  traverseFast bound width depth 0 0 1 4 &&
    traverseFast bound width depth 0 1 2 4

theorem certifiedFast_sound (bound width depth n : ℕ)
    (hw : 1 < width) (hid : depth < width) (hd : bound < 2*3^depth)
    (h : certifiedFast bound width depth = true) (hn : n ≤ bound)
    (hm : 2 ∉ Nat.digits 3 (2^n-1)) : known n = true := by
  let fuel := bound+2
  have hf : bound < 2^fuel := by
    have hb := Nat.lt_two_pow_self (n := bound)
    rw [show fuel = bound+2 by rfl, pow_add]
    omega
  apply certified_sound bound fuel width depth n hf (by omega) hd _ hn hm
  have hq : 4 < (3 : ℕ)^width := by
    calc
      4 < 3^2 := by decide
      _ ≤ 3^width := Nat.pow_le_pow_right (by decide) (by omega)
  have ht : (2 : ℕ)^(2*3^0)%3^width = 4 := by
    rw [show (2 : ℕ)^(2*3^0) = 4 by decide, Nat.mod_eq_of_lt hq]
  have h0 := traverseFast_eq bound fuel width depth 0 0 hf (by simpa using hid) (by positivity)
  have h1 := traverseFast_eq bound fuel width depth 0 1 hf (by simpa using hid) (by
    rw [show fuel = bound+2 by rfl, pow_add]
    have : 0 < (2 : ℕ)^bound := by positivity
    omega)
  rw [ht, pow_zero (2 : ℕ), Nat.mod_eq_of_lt (show 1 < 3^width by omega)] at h0
  rw [ht, pow_one (2 : ℕ), Nat.mod_eq_of_lt (show 2 < 3^width by omega)] at h1
  rw [certified, ← h0, ← h1]
  exact h

end A060318

#print axioms A060318.modPower_eq
#print axioms A060318.digitAt_eq
#print axioms A060318.certified_sound
#print axioms A060318.certifiedFast_sound
