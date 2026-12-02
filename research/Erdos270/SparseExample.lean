import SparseDifference

/-! Explicit doubly exponential positions for a half-linear Liouville difference. -/
namespace Erdos270Binary

def site : ℕ → ℕ
  | 0 => 2
  | r+1 => (site r)^2

lemma site_two (r : ℕ) : 2 ≤ site r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [site]; nlinarith

lemma site_strict : StrictMono site := by
  apply strictMono_nat_of_lt_succ
  intro r
  rw [site]
  nlinarith [site_two r]

lemma site_formula (r : ℕ) : site r = 2^(2^r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [site,ih,pow_succ 2 r,pow_mul]

def sparse (b : ℕ → Bool) (j : ℕ) : Bool :=
  decide (∃ r : Fin (j+1), site r.val=j ∧ b r.val=true)

theorem sparse_site (b : ℕ → Bool) (r : ℕ) : sparse b (site r)=b r := by
  have hr : r<site r+1 := Nat.lt_succ_of_le (site_strict.id_le r)
  unfold sparse
  cases hb : b r with
  | true => exact decide_eq_true ⟨⟨r,hr⟩,rfl,hb⟩
  | false =>
    apply decide_eq_false_iff_not.mpr
    rintro ⟨v,hv,ht⟩
    have hvv : v.val=r := site_strict.injective hv
    rw [hvv,hb] at ht
    contradiction

private lemma sparse_gap (b : ℕ → Bool) {j r : ℕ} (hl : site r<j) (hu : j<site (r+1)) :
    sparse b j=false := by
  unfold sparse
  apply decide_eq_false_iff_not.mpr
  rintro ⟨v,hv,_⟩
  by_cases h : v.val≤r
  · have := site_strict.monotone h
    omega
  · have := site_strict.monotone (show r+1≤v.val by omega)
    omega

theorem sparse_liouville {b c : ℕ → Bool} (hbc : ∀ r, ∃ t>r, b t≠c t) :
    Liouville (Erdos270.series (order (sparse b))-Erdos270.series (order (sparse c))) := by
  apply liouville_of_matching_windows
  intro m
  let r := 4*(m+1)
  let K := site r
  have hK := site_strict.id_le r
  change 4*(m+1) ≤ K at hK
  have h1 : 3*K+4 ≤ 4*K := by omega
  have h2 : 4*m ≤ K := by omega
  have he : (3*K+4)*m ≤ K^2 := calc
    _ ≤ (4*K)*m := Nat.mul_le_mul_right _ h1
    _ = K*(4*m) := by ring
    _ ≤ K*K := Nat.mul_le_mul_left K h2
    _ = K^2 := by ring
  obtain ⟨t,ht,hd⟩ := hbc r
  refine ⟨K,site (r+1),?_,he,?_,site t,site_strict ht,?_⟩
  · change 3*K+4 ≤ 2*K^2+2
    nlinarith
  · intro j hl hu
    rw [sparse_gap b hl hu,sparse_gap c hl hu]
  · simpa only [sparse_site] using hd

theorem explicit_liouville :
    Liouville (Erdos270.series (order (fun _ => false))-
      Erdos270.series (order (sparse (fun _ => true)))) := by
  have hs : sparse (fun _ => false)=(fun _ => false) := by funext j; simp [sparse]
  rw [← hs]
  exact sparse_liouville (fun r => ⟨r+1,by omega,by decide⟩)

#print axioms sparse_liouville
#print axioms explicit_liouville
end Erdos270Binary
