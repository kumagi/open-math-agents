import Centers

/-! Finite local choices for all nine weighted triples of OEIS A256587. -/
namespace A256587Weighted

def weights : List (ℕ × ℕ) := [(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,2),(2,3)]

def oddPart : ℕ → ℕ
  | 3 | 6 | 9 => 3
  | 5 => 5
  | _ => 1

def modulus (c : ℕ) := 32*oddPart c

/-- The period is at most ten. The eight coordinate choices are represented by
the square residues 1 and 9, with positive representatives 1 and 3. -/
def shellOptions (b c : ℕ) := [1,9].flatMap fun x : ℕ =>
  [1,9].flatMap fun y : ℕ => [1,9].map fun z : ℕ => x+b*y+c*z

def passes (b c n e : ℕ) : Bool := Id.run do
  let m := 16*n+e
  let h := modulus c
  return m%32 != 0 && m.gcd (oddPart c) == 1 &&
    ((List.range (2*b*c+1)).all fun d =>
      !((2*b*c)%d == 0 && d%4 != 0 && d%9 != 0 && d%25 != 0) ||
       ((List.range h).all fun s => m%h != d*s^2%h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem table : ∀ w ∈ weights, ∀ j ∈ List.range (2*oddPart w.2),
    ∃ e ∈ shellOptions w.1 w.2, passes w.1 w.2 j e = true := by
  decide +kernel

theorem periodic_shell {b c : ℕ} (hw : (b,c)∈weights) (n : ℕ) :
    ∃ e ∈ shellOptions b c, passes b c (n%(2*oddPart c)) e=true ∧
      (16*n+e)%(modulus c)=(16*(n%(2*oddPart c))+e)%(modulus c) := by
  have hp : 0<2*oddPart c := by simp only [oddPart]; split <;> decide
  obtain ⟨e,he,h⟩ := table (b,c) hw (n%(2*oddPart c)) (List.mem_range.mpr (Nat.mod_lt _ hp))
  refine ⟨e,he,h,?_⟩
  have hm := (Nat.mod_modEq n (2*oddPart c)).mul_left' 16
  exact ((show 16*(n%(2*oddPart c)) ≡ 16*n [MOD modulus c] by
    convert hm using 1; unfold modulus; ring).add_right e).symm

private lemma pos_term {x : ℕ} (hx : 3≤x) (ho : x%2=1) :
    ∃ i, A256587Centers.term i=x^2/16 := by
  have h : 2*((x-3)/2)+3=x := by omega
  exact ⟨(x-3)/2,by rw [A256587Centers.term_square,h]⟩

theorem weighted_bridge {b c x y z n : ℕ} (hx : 3≤x ∧ x%2=1)
    (hy : 3≤y ∧ y%2=1) (hz : 3≤z ∧ z%2=1)
    (hs : x^2+b*y^2+c*z^2=16*n+(x^2%16+b*(y^2%16)+c*(z^2%16))) :
    ∃ i j k, n=A256587Centers.term i+b*A256587Centers.term j+c*A256587Centers.term k := by
  obtain ⟨i,hi⟩ := pos_term hx.1 hx.2
  obtain ⟨j,hj⟩ := pos_term hy.1 hy.2
  obtain ⟨k,hk⟩ := pos_term hz.1 hz.2
  refine ⟨i,j,k,?_⟩
  rw [hi,hj,hk]
  have h (u : ℕ) : u^2%16+16*(u^2/16)=u^2 := Nat.mod_add_div _ _
  have hn : 16*n+(x^2%16+b*(y^2%16)+c*(z^2%16))=
      16*(x^2/16+b*(y^2/16)+c*(z^2/16))+(x^2%16+b*(y^2%16)+c*(z^2%16)) := by
    calc
      _ = x^2+b*y^2+c*z^2 := hs.symm
      _ = (x^2%16+16*(x^2/16))+b*(y^2%16+16*(y^2/16))+c*(z^2%16+16*(z^2/16)) := by
        rw [h x,h y,h z]
      _ = _ := by ring
  omega

#print axioms weighted_bridge
#print axioms table
#print axioms periodic_shell
end A256587Weighted
