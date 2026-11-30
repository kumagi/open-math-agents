import Restrictions

namespace A248197

theorem q_monotone : Monotone q := by
  have hp : Monotone p := fun m n h =>
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h _)
  exact hp.comp hp

/-- If the interval of possible quotients on an m-block contains no
integer, no m in that block can be a witness. -/
theorem reject_block {n l m r : ℕ} (hn : 0 < n) (hl : l ≤ m) (hr : m ≤ r)
    (h : (q r+q n)/(l+n) < (q l+q n+(r+n)-1)/(r+n)) :
    ¬ m+n ∣ q m+q n := by
  rintro ⟨k, hk⟩
  have hup : k ≤ (q r+q n)/(l+n) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      k*(l+n) ≤ k*(m+n) := Nat.mul_le_mul_left k (by omega)
      _ = q m+q n := by simpa [Nat.mul_comm] using hk.symm
      _ ≤ q r+q n := Nat.add_le_add_right (q_monotone hr) _
  have hlo : (q l+q n+(r+n)-1)/(r+n) ≤ k := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have hleft : q l+q n ≤ k*(r+n) := by
      calc
        _ ≤ q m+q n := Nat.add_le_add_right (q_monotone hl) _
        _ = k*(m+n) := by simpa [Nat.mul_comm] using hk
        _ ≤ k*(r+n) := Nat.mul_le_mul_left k (by omega)
    rw [Nat.succ_mul]
    omega
  omega

end A248197

#print axioms A248197.reject_block
