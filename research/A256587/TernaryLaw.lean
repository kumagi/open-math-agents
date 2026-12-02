import DyadicLaw

/-! The sole additional sum obstruction for prescribed summand classes modulo three. -/
namespace A256587TernaryLaw

def summand (i : ℕ) := (i+1)*(i+2)/4

theorem shift36 (r k : ℕ) :
    summand (r+36*k) = summand r+9*(2*r*k+3*k+36*k^2) := by
  unfold summand
  rw [show (r+36*k+1)*(r+36*k+2)=(r+1)*(r+2)+(9*(2*r*k+3*k+36*k^2))*4 by ring]
  rw [Nat.add_mul_div_right _ _ (by decide)]

theorem residue_five (i : ℕ) (hi : summand i % 3 = 2) :
    summand i % 9 = 5 := by
  have ht : ∀ r : Fin 36, summand r % 3 = 2 → summand r % 9 = 5 := by decide
  have hs := shift36 (i%36) (i/36)
  rw [Nat.mod_add_div] at hs
  have hr : summand (i%36) % 3 = 2 := by omega
  have hh := ht ⟨i%36,Nat.mod_lt _ (by decide)⟩ hr
  dsimp at hh
  omega

theorem three_twos (i j k : ℕ) (hi : summand i % 3=2)
    (hj : summand j % 3=2) (hk : summand k % 3=2) :
    (summand i+summand j+summand k)%9=6 := by
  have := residue_five i hi
  have := residue_five j hj
  have := residue_five k hk
  omega

#print axioms three_twos
end A256587TernaryLaw
