import Sparse

/-! Bitmask implementation of the sparse interval certificate checker. -/

namespace GreenSparse

def bits : List ℕ → ℕ
  | [] => 0
  | j::js => 2^j ||| bits js

theorem bits_append (ys zs : List ℕ) : bits (ys++zs) = bits ys ||| bits zs := by
  induction ys with
  | nil => simp [bits]
  | cons j js ih => simp [bits, ih, Nat.or_assoc]

@[simp] theorem bit_mem_iff (ys : List ℕ) (j : ℕ) :
    (bits ys).testBit j = true ↔ j ∈ ys := by
  induction ys with
  | nil => simp [bits]
  | cons i is ih =>
    simp only [bits, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem testBit_bits (ys : List ℕ) (j : ℕ) :
    (bits ys).testBit j = ys.contains j := by
  apply Bool.eq_iff_iff.mpr
  simp

def subtractMask (x y : ℕ) : ℕ := x ^^^ (x &&& y)

theorem bit_subtractMask (x y j : ℕ) :
    (subtractMask x y).testBit j = (x.testBit j && !y.testBit j) := by
  simp only [subtractMask, Nat.testBit_xor, Nat.testBit_land]
  cases x.testBit j <;> cases y.testBit j <;> rfl

theorem optionsBits_eq (p : Progression) (blue : List ℕ) :
    (sites p).filter (fun j => !(bits blue).testBit j) = options p blue := by
  simp [options, testBit_bits]

theorem bits_options (p : Progression) (blue : List ℕ) :
    bits (options p blue) = subtractMask (bits (sites p)) (bits blue) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp [options, List.mem_filter, bit_subtractMask, Bool.and_eq_true, testBit_bits]

theorem disjoint_check (xs ys : List ℕ) :
    ((bits xs &&& bits ys) == 0) = xs.all (fun j => !ys.contains j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro he j hx
    have h := congrArg (fun m : ℕ => m.testBit j) he
    rw [Nat.testBit_land, testBit_bits, testBit_bits] at h
    simpa [hx] using h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land, testBit_bits, testBit_bits]
    by_cases hx : j ∈ xs
    · rw [h j hx]
      simp
    · simp [hx]

theorem empty_check (xs : List ℕ) : (bits xs == 0) = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons j js =>
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      have hj := (bit_mem_iff (j::js) j).mpr List.mem_cons_self
      rw [beq_iff_eq.mp h] at hj
      simp at hj
    · simp

def packBits (n blueMask : ℕ) : ℕ → List Progression → Bool
  | _, [] => true
  | seen, p::rest =>
    let active := subtractMask (bits (sites p)) blueMask
    (valid n p && ((active &&& seen) == 0)) && packBits n blueMask (active ||| seen) rest

theorem packBits_eq (n : ℕ) (blue seen : List ℕ) (ps : List Progression) :
    packBits n (bits blue) (bits seen) ps = packCheck n blue seen ps := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    simp only [packBits, packCheck, ← bits_options, disjoint_check, ← bits_append, ih]

def fastBranches (step : ℕ → ℕ → Certificate → Bool) :
    List ℕ → List Certificate → ℕ → Bool
  | [], [], _ => true
  | j::js, c::cs, excluded => step j excluded c && fastBranches step js cs (2^j ||| excluded)
  | _, _, _ => false

theorem fastBranches_eq (fast : ℕ → ℕ → Certificate → Bool)
    (slow : ℕ → List ℕ → Certificate → Bool)
    (heq : ∀ j excluded t, fast j (bits excluded) t = slow j excluded t)
    (choices : List ℕ) (trees : List Certificate) (exc : List ℕ) :
    fastBranches fast choices trees (bits exc) = checkBranches slow choices trees exc := by
  induction choices generalizing trees exc with
  | nil => cases trees <;> rfl
  | cons j js ih =>
    cases trees with
    | nil => rfl
    | cons c cs =>
      simp only [fastBranches, checkBranches, heq]
      exact congrArg (fun u => slow j exc c && u) (ih cs (j::exc))

def fastCheck (n cap : ℕ) : ℕ → List ℕ → ℕ → Certificate → Bool
  | 0, _, _, _ => false
  | _+1, _, blue, .blocked p =>
    valid n p && (subtractMask (bits (sites p)) blue == 0)
  | _+1, red, blue, .packed ps =>
    decide (cap < red.length+ps.length) && packBits n blue (bits red) ps
  | fuel+1, red, blue, .split p cs =>
    (valid n p && ((bits (sites p) &&& bits red) == 0)) &&
      fastBranches (fun j cut c =>
        fastCheck n cap fuel (j::red) ((bits (red.flatMap (forcedPair j)) ||| cut) ||| blue) c)
        ((sites p).filter (fun j => !blue.testBit j)) cs 0

theorem fastCheck_eq (n cap fuel : ℕ) (red blue : List ℕ) (t : Certificate) :
    fastCheck n cap fuel red (bits blue) t = checkProof n cap fuel red blue t := by
  induction fuel generalizing red blue t with
  | zero => rfl
  | succ fuel ih =>
    cases t with
    | blocked p => simp [fastCheck, checkProof, ← bits_options, empty_check]
    | packed ps => simp [fastCheck, checkProof, packBits_eq]
    | split p cs =>
      simp only [fastCheck, checkProof, disjoint_check, optionsBits_eq]
      have he := fastBranches_eq
        (fun j cut c => fastCheck n cap fuel (j::red) ((bits (red.flatMap (forcedPair j)) ||| cut) ||| bits blue) c)
        (fun j cut c => checkProof n cap fuel (j::red) (extendBlue j red blue cut) c)
        (fun j cut t => by rw [← bits_append, ← bits_append]; exact ih _ _ _)
        (options p blue) cs []
      rw [show bits [] = 0 by rfl] at he
      rw [he]

theorem refuted_of_fastCheck {n cap fuel : ℕ} {red blue : List ℕ} {cert : Certificate}
    (hc : fastCheck n cap fuel red (bits blue) cert = true) : Refuted n cap red blue :=
  refuted_of_check ((fastCheck_eq n cap fuel red blue cert).symm ▸ hc)

end GreenSparse

#print axioms GreenSparse.refuted_of_fastCheck
