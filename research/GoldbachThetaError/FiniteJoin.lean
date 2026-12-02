import FiniteWeight
namespace GoldbachPrimeBlocks

theorem next_wheel {v q B t : ℕ} (hv : v=primorial B) (hB : 1 ≤ B) (ht : B ≤ t)
    (hc : t < (B+1)^2) (hcalc : q=v*blockProduct v (B+1) (t-B)) : q=primorial t := by
  have hh := primorial_block hv hB (le_refl B) (t-B) (by omega)
  rw [show B+(t-B)=t by omega,← hv] at hh
  exact hcalc.trans hh.symm

theorem initial_bounds {B wheel lo hi : ℕ} (hw : wheel = primorial B)
    (hl : lowLog wheel = lo) (hu : highLog wheel = hi) : (Bounds.mk B lo hi).valid := by
  unfold Bounds.valid
  dsimp only
  rw [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast,← hw,← hl,← hu]
  exact scaled_log (hw ▸ primorial_pos B)

theorem seed_step {wheel B len : ℕ} {s t : Bounds} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (ha : B ≤ s.x) (hc : s.x+len < (B+1)^2) (hh : advance wheel len s=t) :
    s.valid → t.valid := fun hv => hh ▸ advance_valid hv hw hB ha hc

def Span (s t : Bounds) : Prop :=
  s.valid → t.valid ∧ ∀ n, s.x < n → n ≤ t.x → target n

theorem span_trans {s t u : Bounds} (hst : Span s t) (htu : Span t u) : Span s u := by
  intro hs
  obtain ⟨ht,h1⟩ := hst hs
  obtain ⟨hu,h2⟩ := htu ht
  exact ⟨hu,fun n h h' => if hh : n ≤ t.x then h1 n h hh else h2 n (by omega) h'⟩

theorem span_run {wheel w fuel B : ℕ} {s t : Bounds} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (ha : B ≤ s.x) (hx : s.x ≤ t.x) (hc : t.x < (B+1)^2)
    (hweight : weightBound (cutoff s.x t.x) ≤ w)
    (hcpt : run wheel w t.x fuel s = some t) : Span s t := by
  intro hs
  obtain ⟨ht, hgood⟩ := run_sound hw hB hc fuel ha hx hs hcpt
  exact ⟨ht,fun n hl hu => target_of_good (by omega : 1 ≤ s.x) hl.le hu (hgood n hl hu) hweight⟩

end GoldbachPrimeBlocks
