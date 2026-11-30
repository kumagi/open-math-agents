import Mathlib

/-! The quotient bound used to skip entire intervals in the A248197 search. -/

namespace A248197Skip

structure Block where
  left : ℕ
  right : ℕ
  qLeft : ℕ
  qRight : ℕ

/-- The interval for the quotient computed from the two endpoint values. -/
def excludes (n qn : ℕ) (b : Block) : Bool :=
  decide ((b.qRight + qn)/(b.left + 1 + n) <
    (b.qLeft + 1 + qn + b.right + n - 1)/(b.right + n))

/-- An excluded block cannot contain a witness for any strictly increasing sequence
with its recorded endpoint values. -/
theorem sound {Q : ℕ → ℕ} (hQ : StrictMono Q) {n : ℕ} {b : Block}
    (hLeft : Q b.left = b.qLeft) (hRight : Q b.right = b.qRight)
    (he : excludes n (Q n) b = true) (m : ℕ)
    (hmL : b.left < m) (hmR : m ≤ b.right) :
    ¬ (m+n) ∣ (Q m + Q n) := by
  intro hdiv
  obtain ⟨k,hk⟩ := hdiv
  have hL : b.qLeft + 1 ≤ Q m := by
    rw [← hLeft]
    exact Nat.succ_le_of_lt (hQ hmL)
  have hR : Q m ≤ b.qRight := hRight ▸ (hQ.monotone hmR)
  have hm0 : 0 < b.right+n := by omega
  have hbelow : b.qLeft + 1 + Q n ≤ k*(b.right+n) := by
    calc
      _ ≤ Q m+Q n := by omega
      _ = k*(m+n) := by simpa [Nat.mul_comm] using hk
      _ ≤ _ := Nat.mul_le_mul_left k (by omega)
  have habove : k*(b.left+1+n) ≤ b.qRight+Q n := by
    calc
      _ ≤ k*(m+n) := Nat.mul_le_mul_left k (by omega)
      _ = Q m+Q n := by simpa [Nat.mul_comm] using hk.symm
      _ ≤ _ := by omega
  have hceil : (b.qLeft + 1 + Q n + b.right + n - 1)/(b.right+n) ≤ k := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hm0).mpr
    rw [Nat.succ_mul]
    omega
  have hfloor : k ≤ (b.qRight+Q n)/(b.left+1+n) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr habove
  have hstrict := of_decide_eq_true he
  omega

end A248197Skip

#print axioms A248197Skip.sound
