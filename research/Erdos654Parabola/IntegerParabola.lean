import FormalConjectures.ErdosProblems.«654»

/-! A full pinned-distance theorem for finite subsets of the integer parabola. -/

namespace Erdos654IntegerParabola

/-- Squared Euclidean distance between the parameters on the integer parabola. -/
def squaredDistance (t u : ℤ) : ℤ := (u - t)^2 + (u^2 - t^2)^2

private lemma equal_distance_factor {t u v : ℤ} (hne : u ≠ v)
    (h : squaredDistance t u = squaredDistance t v) :
    (u + v) * (u^2 + v^2 + 1 - 2 * t^2) = 2 * t := by
  have hfactor :
      (u - v) * ((u + v) * (u^2 + v^2 + 1 - 2 * t^2) - 2 * t) =
        squaredDistance t u - squaredDistance t v := by
    unfold squaredDistance
    ring
  rw [h, sub_self] at hfactor
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne))

private lemma not_sq_three (t : ℤ) (ht : 0 < t) : t^2 ≠ 3 := by
  intro h
  by_cases h1 : t = 1
  · norm_num [h1] at h
  · have ht2 : 1 < t := by omega
    nlinarith [sq_nonneg (t - 2)]

private lemma no_zero_collision {t v : ℤ} (ht : 0 < t) (hv : t ≤ |v|) (hvt : v ≠ t)
    (h : v * (v^2 + 1 - 2 * t^2) = 2 * t) : False := by
  let k : ℤ := v^2 + 1 - 2 * t^2
  change v * k = 2 * t at h
  have habs : |v| * |k| = 2 * t := by
    simpa [abs_mul, abs_of_pos ht] using congrArg (abs : ℤ → ℤ) h
  have hk : 1 ≤ |k| := by
    by_contra! hn
    have h0 : |k| = 0 := by have := abs_nonneg k; omega
    rw [h0, mul_zero] at habs
    omega
  by_cases he : |v| = t
  · have hneg : v = -t := by
      rcases abs_choice v with hpos | hneg
      · exact (hvt (hpos.symm.trans he)).elim
      · omega
    have hs : v^2 = t^2 := by rw [hneg, neg_sq]
    have heq : (-t) * (k + 2) = 0 := by rw [← hneg]; linear_combination h + 2*hneg
    have hk' : k = -2 := by
      have h2 := (mul_eq_zero.mp heq).resolve_left (by omega)
      omega
    have ht3 : t^2 = 3 := by
      dsimp [k] at hk'
      rw [hs] at hk'
      omega
    exact not_sq_three t ht ht3
  · have hv' : t < |v| := lt_of_le_of_ne hv (Ne.symm he)
    have hk' : |k| = 1 := by
      by_contra! hne
      have hk2 : 2 ≤ |k| := by omega
      have hle := mul_le_mul_of_nonneg_left hk2 (abs_nonneg v)
      omega
    have hv2 : |v| = 2 * t := by simpa [hk'] using habs
    have hvSq : v^2 = (2*t)^2 := by rw [← hv2, sq_abs]
    have hk3 : 3 ≤ k := by
      dsimp [k]
      rw [hvSq]
      have h := mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ t+1 by omega)
      nlinarith
    have : k ≤ 1 := hk' ▸ le_abs_self k
    omega

private theorem pin_pos {t u v : ℤ} (ht : 0 < t)
    (hu : u = 0 ∨ t ≤ |u|) (hv : v = 0 ∨ t ≤ |v|)
    (hut : u ≠ t) (hvt : v ≠ t)
    (h : squaredDistance t u = squaredDistance t v) : u = v := by
  by_contra hne
  have hf := equal_distance_factor hne h
  rcases hu with rfl | hu
  · rcases hv with rfl | hv
    · exact hne rfl
    · exact no_zero_collision ht hv hvt (by simpa using hf)
  rcases hv with rfl | hv
  · exact no_zero_collision ht hu hut (by simpa using hf)
  let k : ℤ := u^2 + v^2 + 1 - 2 * t^2
  change (u + v) * k = 2 * t at hf
  have huv : u+v ≠ 0 := by intro he; rw [he, zero_mul] at hf; omega
  have hlarge : t + 1 ≤ |u| ∨ t + 1 ≤ |v| := by
    by_contra! h
    have hu' : |u| = t := by omega
    have hv' : |v| = t := by omega
    rcases abs_choice u with h1 | h1 <;> rcases abs_choice v with h2 | h2 <;> omega
  have hsq (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ |u|) : a^2 ≤ u^2 := by
    rw [← sq_abs u]
    gcongr
  have hsq' (a : ℤ) (ha : 0 ≤ a) (hb : a ≤ |v|) : a^2 ≤ v^2 := by
    rw [← sq_abs v]
    gcongr
  have hk : 2*t + 2 ≤ k := by
    dsimp [k]
    rcases hlarge with h | h
    · nlinarith [hsq (t+1) (by omega) h, hsq' t (by omega) hv]
    · nlinarith [hsq t (by omega) hu, hsq' (t+1) (by omega) h]
  have habs : |u+v| * |k| = 2 * t := by
    simpa [abs_mul, abs_of_pos ht] using congrArg (abs : ℤ → ℤ) hf
  have hunit : 1 ≤ |u+v| := by
    have hz : |u+v| ≠ 0 := abs_ne_zero.mpr huv
    have := abs_nonneg (u+v)
    omega
  have hbound := mul_le_mul_of_nonneg_right hunit (abs_nonneg k)
  rw [one_mul, habs, abs_of_nonneg (by omega : 0 ≤ k)] at hbound
  omega

/-- A nonzero parameter of least absolute value has no distance collisions. -/
theorem least_nonzero_pin {t u v : ℤ} (ht : t ≠ 0)
    (hu : u = 0 ∨ |t| ≤ |u|) (hv : v = 0 ∨ |t| ≤ |v|)
    (hut : u ≠ t) (hvt : v ≠ t)
    (h : squaredDistance t u = squaredDistance t v) : u = v := by
  by_cases hp : 0 < t
  · rw [abs_of_pos hp] at hu hv
    exact pin_pos hp hu hv hut hvt h
  have hn : 0 < -t := by omega
  rw [abs_of_neg (by omega : t < 0)] at hu hv
  have hu' : -u = 0 ∨ -t ≤ |-u| := by simpa using hu
  have hv' : -v = 0 ∨ -t ≤ |-v| := by simpa using hv
  have hmirror (s : ℤ) : squaredDistance (-t) (-s) = squaredDistance t s := by
    unfold squaredDistance
    ring
  have he := pin_pos hn hu' hv' (by omega) (by omega)
    (by rwa [hmirror, hmirror])
  omega


open Finset

/-- The integer parameter mapped to the parabola in the Euclidean plane. -/
noncomputable def point (t : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(t : ℝ), (t : ℝ)^2]

lemma point_injective : Function.Injective point := by
  intro t u h
  have he : (t : ℝ) = (u : ℝ) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p.ofLp (0 : Fin 2)) h
  exact_mod_cast he

lemma dist_sq (t u : ℤ) : dist (point u) (point t)^2 = (squaredDistance t u : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [point, Real.dist_eq, sq_abs, squaredDistance]

/-- Some point sees all other points at distinct distances on the integer parabola. -/
theorem full_pinned_distance (S : Finset ℤ) (hS : S.Nonempty) :
    ∃ t ∈ S, distinctDistancesFrom (S.image point) (point t) = S.card - 1 := by
  classical
  by_cases hn : (S.erase 0).Nonempty
  · obtain ⟨t, ht, hmin⟩ := exists_min_image (S.erase 0) (fun u : ℤ => |u|) hn
    have htS := mem_of_mem_erase ht
    have ht0 := ne_of_mem_erase ht
    have hbound (u : ℤ) (hu : u ∈ S) : u = 0 ∨ |t| ≤ |u| := by
      by_cases h : u = 0
      · exact Or.inl h
      · exact Or.inr (hmin u (mem_erase.mpr ⟨h, hu⟩))
    refine ⟨t, htS, ?_⟩
    have hcard :
        ((S.erase t).image (fun u => dist (point u) (point t))).card = S.card - 1 := by
      rw [card_image_of_injOn, card_erase_of_mem htS]
      intro u hu v hv he
      have hd := congrArg (fun r : ℝ => r^2) he
      change dist (point u) (point t)^2 = dist (point v) (point t)^2 at hd
      rw [dist_sq, dist_sq] at hd
      have hz : squaredDistance t u = squaredDistance t v := by exact_mod_cast hd
      exact least_nonzero_pin ht0 (hbound _ (mem_of_mem_erase hu))
        (hbound _ (mem_of_mem_erase hv)) (ne_of_mem_erase hu) (ne_of_mem_erase hv) hz
    unfold distinctDistancesFrom
    convert hcard using 2
    ext d
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨p, ⟨hne, hp⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hp
      exact ⟨u, ⟨fun he => hne (congrArg point he), hu⟩, rfl⟩
    · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
      exact ⟨point u, ⟨fun he => hne (point_injective he), ⟨u, hu, rfl⟩⟩, rfl⟩
  · have hs : S = {0} := by
      obtain ⟨t, ht⟩ := hS
      have ht0 : t = 0 := by
        by_contra h
        exact hn ⟨t, mem_erase.mpr ⟨h, ht⟩⟩
      subst t
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx => by
        by_contra h
        exact hn ⟨x, mem_erase.mpr ⟨h, hx⟩⟩,
        fun h => h ▸ ht⟩
    subst S
    refine ⟨0, by simp, ?_⟩
    simp [distinctDistancesFrom]

end Erdos654IntegerParabola

#print axioms Erdos654IntegerParabola.least_nonzero_pin

#print axioms Erdos654IntegerParabola.full_pinned_distance
