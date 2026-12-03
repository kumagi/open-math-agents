import Mathlib

namespace A256587ScreenTriangles

def tri (a : ℕ) := a*(a+1)/2
def evenPart (a : ℕ) := 2*(a/2)
def term (i : ℕ) := (i+1)*(i+2)/4

theorem tri_id (a : ℕ) : 2*tri a = a*(a+1) := by
  have hd : 2 ∣ a*(a+1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  unfold tri
  exact Nat.mul_div_cancel' hd

theorem odd_square (a : ℕ) : (2*a+1)^2 = 8*tri a+1 := by
  have h := tri_id a
  nlinarith only [h]

theorem term_tri (i : ℕ) : 2*term i = evenPart (tri (i+1)) := by
  unfold term evenPart tri
  rw [Nat.div_div_eq_div_mul]

def A (a b c : ℕ) := tri a+6*tri b+8*tri c
def B (a b c : ℕ) := tri a+2*tri b+24*tri c

theorem even_A (a b c : ℕ) : evenPart (A a b c) = evenPart (tri a)+6*tri b+8*tri c := by
  unfold evenPart A
  omega

theorem even_B (a b c : ℕ) : evenPart (B a b c) = evenPart (tri a)+2*tri b+24*tri c := by
  unfold evenPart B
  omega

theorem seven_norm (b c : ℕ) :
    (2*(2*c+1))^2 + 3*(2*b+1)^2 = 4*(6*tri b+8*tri c)+7 := by
  have hb := odd_square b
  have hc := odd_square c
  nlinarith only [hb,hc]

theorem five_norm (b c : ℕ) :
    (2*b+1)^2 + 3*(2*(2*c+1))^2 = 4*(2*tri b+24*tri c)+13 := by
  have hb := odd_square b
  have hc := odd_square c
  nlinarith only [hb,hc]

theorem norm_residues (u v : ℕ) :
    ((u^2+3*v^2)%8=7 → u%4=2 ∧ v%2=1) ∧
    ((u^2+3*v^2)%8=5 → u%2=1 ∧ v%4=2) := by
  have table : ∀ a b : Fin 8,
      ((((a:ℕ)^2+3*(b:ℕ)^2)%8=7 → (a:ℕ)%4=2 ∧ (b:ℕ)%2=1) ∧
       (((a:ℕ)^2+3*(b:ℕ)^2)%8=5 → (a:ℕ)%2=1 ∧ (b:ℕ)%4=2)) := by decide
  have hh := table ⟨u%8, by omega⟩ ⟨v%8, by omega⟩
  dsimp at hh
  have red : (u^2+3*v^2)%8=((u%8)^2+3*(v%8)^2)%8 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  omega

def norm (M : ℕ) := ∃ u v : ℤ, u^2+3*v^2=(M:ℤ)

theorem norm_nat (M : ℕ) : norm M ↔ ∃ u v : ℕ, u^2+3*v^2=M := by
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨u.natAbs,v.natAbs,?_⟩
    have hh : (u.natAbs:ℤ)^2+3*(v.natAbs:ℤ)^2=(M:ℤ) := by
      simpa only [Int.natCast_natAbs,sq_abs] using h
    exact_mod_cast hh
  · rintro ⟨u,v,h⟩
    exact ⟨u,v,by exact_mod_cast h⟩

theorem seven_iff (M : ℕ) (hm : M%8=7) :
    norm M ↔ ∃ b c, M=4*(6*tri b+8*tri c)+7 := by
  rw [norm_nat]
  constructor
  · rintro ⟨u,v,h⟩
    have hp := (norm_residues u v).1 (by omega)
    have hu : u=2*(2*(u/4)+1) := by omega
    have hv : v=2*(v/2)+1 := by omega
    refine ⟨v/2,u/4,?_⟩
    calc
      M = u^2+3*v^2 := h.symm
      _ = (2*(2*(u/4)+1))^2+3*(2*(v/2)+1)^2 := by conv_lhs => rw [hu,hv]
      _ = _ := seven_norm _ _
  · rintro ⟨b,c,rfl⟩
    exact ⟨2*(2*c+1),2*b+1,seven_norm b c⟩

theorem five_iff (M : ℕ) (hm : M%8=5) :
    norm M ↔ ∃ b c, M=4*(2*tri b+24*tri c)+13 := by
  rw [norm_nat]
  constructor
  · rintro ⟨u,v,h⟩
    have hp := (norm_residues u v).2 (by omega)
    have hu : u=2*(u/2)+1 := by omega
    have hv : v=2*(2*(v/4)+1) := by omega
    refine ⟨u/2,v/4,?_⟩
    calc
      M = u^2+3*v^2 := h.symm
      _ = (2*(u/2)+1)^2+3*(2*(2*(v/4)+1))^2 := by conv_lhs => rw [hu,hv]
      _ = _ := five_norm _ _
  · rintro ⟨b,c,rfl⟩
    exact ⟨2*b+1,2*(2*c+1),five_norm b c⟩

def target (m M : ℕ) :=
  (m%2=0 ∧ M=4*m+7) ∨ (m%2=1 ∧ (M=4*m+1 ∨ M=4*m+3 ∨ M=4*m+9))

def residual (m : ℕ) := ∃ M : ℕ, target m M ∧ norm M

theorem residual_iff (m : ℕ) : residual m ↔ ∃ b c,
    m=6*tri b+8*tri c ∨ m=6*tri b+8*tri c+1 ∨
    m=2*tri b+24*tri c+1 ∨ m=2*tri b+24*tri c+3 := by
  constructor
  · rintro ⟨M,ht,h⟩
    rcases ht with ⟨hp,hM⟩ | ⟨hp,hM | hM | hM⟩
    · obtain ⟨b,c,hm⟩ := (seven_iff M (by omega)).mp h
      exact ⟨b,c,by omega⟩
    · obtain ⟨b,c,hm⟩ := (five_iff M (by omega)).mp h
      exact ⟨b,c,by omega⟩
    · obtain ⟨b,c,hm⟩ := (seven_iff M (by omega)).mp h
      exact ⟨b,c,by omega⟩
    · obtain ⟨b,c,hm⟩ := (five_iff M (by omega)).mp h
      exact ⟨b,c,by omega⟩
  · rintro ⟨b,c,h|h|h|h⟩
    · exact ⟨4*m+7,Or.inl ⟨by omega,rfl⟩,(seven_iff _ (by omega)).mpr ⟨b,c,by omega⟩⟩
    · exact ⟨4*m+3,Or.inr ⟨by omega,Or.inr (Or.inl rfl)⟩,(seven_iff _ (by omega)).mpr ⟨b,c,by omega⟩⟩
    · exact ⟨4*m+9,Or.inr ⟨by omega,Or.inr (Or.inr rfl)⟩,(five_iff _ (by omega)).mpr ⟨b,c,by omega⟩⟩
    · exact ⟨4*m+1,Or.inr ⟨by omega,Or.inl rfl⟩,(five_iff _ (by omega)).mpr ⟨b,c,by omega⟩⟩

def screen (n : ℕ) := ∃ i m M : ℕ, n=m+2*term i ∧ target m M ∧ norm M

theorem every_index (a : ℕ) : ∃ i, 2*term i=evenPart (tri a) := by
  cases a with
  | zero => exact ⟨0,by decide⟩
  | succ a => exact ⟨a,term_tri a⟩

theorem screen_iff (n : ℕ) : screen n ↔ ∃ a b c,
    n=evenPart (A a b c) ∨ n=evenPart (A a b c)+1 ∨
    n=evenPart (B a b c)+1 ∨ n=evenPart (B a b c)+3 := by
  constructor
  · rintro ⟨i,m,M,hn,ht,hm⟩
    obtain ⟨b,c,h⟩ := (residual_iff m).mp ⟨M,ht,hm⟩
    refine ⟨i+1,b,c,?_⟩
    rw [even_A, even_B]
    have hi := term_tri i
    omega
  · rintro ⟨a,b,c,h⟩
    rw [even_A,even_B] at h
    obtain ⟨i,hi⟩ := every_index a
    have hn : 2*term i ≤ n := by omega
    let m := n-2*term i
    have hm : residual m := (residual_iff m).mpr ⟨b,c,by dsimp [m]; omega⟩
    obtain ⟨M,ht,hh⟩ := hm
    exact ⟨i,m,M,by dsimp [m]; omega,ht,hh⟩

#print axioms screen_iff
end A256587ScreenTriangles
