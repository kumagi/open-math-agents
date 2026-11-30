import Mathlib

namespace A361190

inductive Letter where
  | up
  | down
  | left
deriving DecidableEq

/-- A word split immediately after each down step. Bits mark up and left steps. -/
inductive DownBlocks where
  | final (tail : List Bool)
  | more (head : List Bool) (tail : DownBlocks)
deriving DecidableEq

def bitLetter : Bool → Letter
  | true => .up
  | false => .left

def DownBlocks.prependBit (b : Bool) : DownBlocks → DownBlocks
  | .final tail => .final (b :: tail)
  | .more head tail => .more (b :: head) tail

def DownBlocks.decode : DownBlocks → List Letter
  | .final tail => tail.map bitLetter
  | .more head tail => head.map bitLetter ++ .down :: tail.decode

def encode : List Letter → DownBlocks
  | [] => .final []
  | .up :: tail => (encode tail).prependBit true
  | .down :: tail => .more [] (encode tail)
  | .left :: tail => (encode tail).prependBit false

theorem decode_prependBit (b : Bool) (w : DownBlocks) :
    (w.prependBit b).decode = bitLetter b :: w.decode := by
  cases w <;> rfl

theorem decode_encode (w : List Letter) : (encode w).decode = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [encode, decode_prependBit, DownBlocks.decode, bitLetter, ih]

theorem encode_prependBits (bs : List Bool) (w : List Letter) :
    encode (bs.map bitLetter ++ w) = bs.foldr DownBlocks.prependBit (encode w) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [encode, bitLetter, ih]

theorem encode_decode (w : DownBlocks) : encode w.decode = w := by
  induction w with
  | final bits =>
    change encode (bits.map bitLetter) = _
    rw [← List.append_nil (bits.map bitLetter), encode_prependBits]
    induction bits with
    | nil => rfl
    | cons b bs ih => rw [List.foldr_cons, ih]; rfl
  | more bits tail ih =>
    rw [DownBlocks.decode, encode_prependBits]
    simp only [encode, ih]
    induction bits with
    | nil => rfl
    | cons b bs ih => rw [List.foldr_cons, ih]; rfl

def wordEquiv : List Letter ≃ DownBlocks :=
  ⟨encode, DownBlocks.decode, decode_encode, encode_decode⟩

def allowed (x y : ℤ) := 0 ≤ x ∧ 0 ≤ y

/-- Compute the endpoint in slack coordinates (height, distance below the diagonal). -/
def endpoint (x y : ℤ) : List Letter → ℤ × ℤ
  | [] => (x, y)
  | .up :: w => endpoint (x+1) y w
  | .down :: w => endpoint (x-1) (y+2) w
  | .left :: w => endpoint x (y-1) w

/-- Every vertex, including the initial vertex, stays in the nonnegative quadrant. -/
def stays (x y : ℤ) : List Letter → Prop
  | [] => allowed x y
  | .up :: w => allowed x y ∧ stays (x+1) y w
  | .down :: w => allowed x y ∧ stays (x-1) (y+2) w
  | .left :: w => allowed x y ∧ stays x (y-1) w

theorem bit_run_endpoint (x y : ℤ) (bits : List Bool) (w : List Letter) :
    endpoint x y (bits.map bitLetter ++ w) =
      endpoint (x + (bits.count true : ℤ)) (y - (bits.count false : ℤ)) w := by
  induction bits generalizing x y with
  | nil => simp
  | cons b tail ih =>
    cases b <;> simp [bitLetter, endpoint, ih, Nat.cast_add] <;>
      congr 1 <;> omega

/-- A run of up and left steps has its lowest height at the start and its
lowest distance below the diagonal at the end. -/
theorem bit_run_stays (x y : ℤ) (bits : List Bool) (w : List Letter) :
    stays x y (bits.map bitLetter ++ w) ↔
      0 ≤ x ∧ (bits.count false : ℤ) ≤ y ∧
        stays (x + (bits.count true : ℤ)) (y - (bits.count false : ℤ)) w := by
  induction bits generalizing x y with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.count_nil, Nat.cast_zero,
      add_zero, sub_zero]
    have starts : stays x y w → allowed x y := by
      cases w with
      | nil => exact id
      | cons c cs => cases c <;> exact And.left
    exact ⟨fun h => ⟨(starts h).1, (starts h).2, h⟩, fun h => h.2.2⟩
  | cons b tail ih =>
    have hff : (false == false) = true := rfl
    have hft : (false == true) = false := rfl
    have htf : (true == false) = false := rfl
    have htt : (true == true) = true := rfl
    cases b <;>
      simp only [List.map_cons, List.cons_append, bitLetter, stays, ih, allowed,
        List.count_cons, hff, hft, htf, htt, Bool.false_eq_true, if_true, if_false,
        Nat.cast_add, Nat.cast_one, add_zero]
    · rw [show y - 1 - (tail.count false : ℤ) = y - ((tail.count false : ℤ) + 1) by ring]
      constructor
      · rintro ⟨⟨hx, hy⟩, _, hcount, hw⟩
        exact ⟨hx, by omega, hw⟩
      · rintro ⟨hx, hcount, hw⟩
        exact ⟨⟨hx, by omega⟩, hx, by omega, hw⟩
    · rw [show x + 1 + (tail.count true : ℤ) = x + ((tail.count true : ℤ) + 1) by ring]
      constructor
      · rintro ⟨⟨hx, hy⟩, _, hcount, hw⟩
        exact ⟨hx, hcount, hw⟩
      · rintro ⟨hx, hcount, hw⟩
        exact ⟨⟨hx, by omega⟩, by omega, hcount, hw⟩

/-- For an intermediate block, testing the shifted endpoint checks all the
vertices before the down step. The continuation starts at the unshifted endpoint. -/
theorem block_stays (x y : ℤ) (hx : 0 ≤ x) (bits : List Bool) (w : List Letter) :
    stays x (y+2) (bits.map bitLetter ++ Letter.down :: w) ↔
      0 ≤ x + (bits.count true : ℤ) - 1 ∧ 0 ≤ y + 2 - (bits.count false : ℤ) ∧
        stays (x + (bits.count true : ℤ) - 1) (y + 4 - (bits.count false : ℤ)) w := by
  rw [bit_run_stays, stays]
  unfold allowed
  rw [show y + 2 - (bits.count false : ℤ) + 2 = y + 4 - (bits.count false : ℤ) by ring]
  have starts : stays (x + (bits.count true : ℤ) - 1)
      (y + 4 - (bits.count false : ℤ)) w → 0 ≤ x + (bits.count true : ℤ) - 1 := by
    cases w with
    | nil => exact And.left
    | cons c cs => cases c <;> exact fun h => h.1.1
  constructor
  · rintro ⟨_, hl, _, h⟩
    exact ⟨starts h, by omega, h⟩
  · rintro ⟨hu, hl, h⟩
    exact ⟨hx, by omega, ⟨by omega, hl⟩, h⟩

end A361190

#print axioms A361190.wordEquiv
#print axioms A361190.block_stays
