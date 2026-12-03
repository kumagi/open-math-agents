import ScreenTriangles

namespace A256587ScreenTriangles

def atIndex (n i : ℕ) : Prop :=
  ∃ m M, n=m+2*term i ∧ target m M ∧ norm M

private theorem obstruction (M p : ℕ) (hp : p.Prime)
    (hn : @legendreSym p ⟨hp⟩ (-3) = -1)
    (h1 : (p:ℤ) ∣ (M:ℤ)) (h2 : ¬(p:ℤ)^2 ∣ (M:ℤ)) : ¬norm M := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro ⟨u,v,huv⟩
  have hd : (p:ℤ) ∣ u^2-(-3:ℤ)*v^2 := by convert h1 using 1; linarith
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := legendreSym.prime_dvd_of_eq_neg_one hn hd
  apply h2
  refine ⟨a^2+3*b^2,?_⟩
  rw [←huv,ha,hb]
  ring

private def targets : List ℕ := [3921861,3921863,3921869,3921909,3921911,3921917,3921957,3921959,3921965,3922005,3922007,3922013,3922045,3922047,3922053,3922077,3922079,3922085,3922109,3922111,3922117,3922141,3922143,3922149,3922165,3922167,3922173,3922181,3922183,3922189,3922197,3922199,3922205,3922213,3922215,3922221,3922223,3922229]

private theorem excluded {M : ℕ} (h : M ∈ targets) : ¬norm M := by
  simp only [targets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact obstruction _ 677 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 11 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 971 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 1307303 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 80039 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 17 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 33521 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 3921959 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 3922007 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 3922013 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 29 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 17 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 257 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 560297 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 3922109 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 71 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 113 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 89 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 59 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 11 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 23 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 137 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 401 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 41 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 17 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 47 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 6869 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 23 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 5 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 29 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 17 (by norm_num) (by norm_num) (by decide) (by decide)
  · exact obstruction _ 239 (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 2048 in
private theorem listed : ∀ j : Fin 2, ∀ i : Fin 13, ∀ d : Fin 10,
    let m := 980554+(j:ℕ)-2*term i
    target m (4*m+d) → (4*m+d) ∈ targets := by
  unfold target
  decide +kernel

theorem pair_least (j : ℕ) (hj : j<2) :
    atIndex (980554+j) 13 ∧ ∀ i<13, ¬ atIndex (980554+j) i := by
  constructor
  · have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl
    · exact ⟨980450,3921807,by decide,by unfold target; decide,1830,437,by decide⟩
    · exact ⟨980451,3921807,by decide,by unfold target; decide,1830,437,by decide⟩
  · rintro i hi ⟨m,M,hn,ht,hM⟩
    have hm : 980554+j-2*term i=m := by omega
    obtain ⟨d,hd⟩ : ∃ d : Fin 10, M=4*m+d := by
      rcases ht with ⟨_,h⟩ | ⟨_,h|h|h⟩
      · exact ⟨7,h⟩
      · exact ⟨1,h⟩
      · exact ⟨3,h⟩
      · exact ⟨9,h⟩
    have mem := listed ⟨j,hj⟩ ⟨i,hi⟩ d
    dsimp only at mem
    rw [hm,←hd] at mem
    exact excluded (mem ht) hM

#print axioms pair_least
end A256587ScreenTriangles
