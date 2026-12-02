import FiniteJoin

/-! Verify the proposed logarithmic increments using the literal interval
endpoints in each trace. This avoids re-evaluating earlier prime products
when checking the next interval. -/
namespace GoldbachPrimeBlocks

def certLog (v k : ℕ) : Bool := decide (2^k ≤ v^16) && decide (v^16 < 2^(k+1))

private lemma certLog_sound {v k : ℕ} (h : certLog v k) : (v^16).log2=k := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have hl' : 2^k ≤ v^16 := of_decide_eq_true hl
  have hp : 0<v^16 := lt_of_lt_of_le (by positivity : 0<2^k) hl'
  exact (Nat.log2_eq_iff hp.ne').mpr ⟨hl',of_decide_eq_true hu⟩

def traceRun (wheel w : ℕ) : List (ℕ × ℕ) → Bounds → Option Bounds
  | [], s => some s
  | (b,k) :: rest, s =>
    let t : Bounds := ⟨b, s.lo + k*693147180, s.hi + (k+1)*693147181⟩
    if s.x ≤ b && certLog (blockProduct wheel (s.x+1) (b-s.x)) k && fits s t w
    then traceRun wheel w rest t else none

theorem trace_sound {wheel w B cap : ℕ} (hw : wheel = primorial B) (hB : 1 ≤ B)
    (hc : cap < (B+1)^2) (rows : List (ℕ × ℕ)) {s u : Bounds}
    (ha : B ≤ s.x) (hv : s.valid) (hrows : ∀ r ∈ rows, r.1 ≤ cap)
    (hr : traceRun wheel w rows s = some u) :
    u.valid ∧ ∀ n, s.x < n → n ≤ u.x → good n w := by
  induction rows generalizing s with
  | nil =>
    have he : s=u := Option.some.inj hr
    subst u
    exact ⟨hv,fun n hn hn' => (by omega : False).elim⟩
  | cons row rows ih =>
    obtain ⟨b,k⟩ := row
    let t : Bounds := ⟨b,s.lo+k*693147180,s.hi+(k+1)*693147181⟩
    change (if decide (s.x ≤ b) && certLog (blockProduct wheel (s.x+1) (b-s.x)) k && fits s t w
      then traceRun wheel w rows t else none) = some u at hr
    split at hr
    · rename_i h
      obtain ⟨hab,hlog,hfit⟩ : s.x ≤ b ∧
          certLog (blockProduct wheel (s.x+1) (b-s.x)) k ∧ fits s t w := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
      have hk := certLog_sound hlog
      have hb := hrows (b,k) (by simp)
      have hs : s.x+(b-s.x)=b := by omega
      have ht : advance wheel (b-s.x) s = t := by
        simp only [advance,t,lowLog,highLog,hk,hs]
      have htv := ht ▸ advance_valid hv hw hB ha (by omega : s.x+(b-s.x)<(B+1)^2)
      have hat : B ≤ t.x := ha.trans hab
      obtain ⟨hu,hh⟩ := ih hat htv (fun r hmem => hrows r (List.mem_cons_of_mem _ hmem)) hr
      exact ⟨hu,fun n hl hu => if h : n ≤ t.x then fits_sound hv htv hfit hl.le h else hh n (by omega) hu⟩
    · contradiction

def traceCheck (wheel w cap : ℕ) (rows : List (ℕ × ℕ)) (s t : Bounds) : Bool :=
  rows.all (fun r => decide (r.1 ≤ cap)) && decide (traceRun wheel w rows s = some t)

theorem span_trace {wheel w B : ℕ} {rows : List (ℕ × ℕ)} {s t : Bounds}
    (hw : wheel = primorial B) (hB : 1 ≤ B) (ha : B ≤ s.x)
    (hc : t.x < (B+1)^2) (hweight : weightBound (cutoff s.x t.x) ≤ w)
    (h : traceCheck wheel w t.x rows s t) : Span s t := by
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp h
  intro hs
  obtain ⟨ht,hg⟩ := trace_sound hw hB hc rows ha hs
    (fun r hmem => of_decide_eq_true ((List.all_eq_true.mp hb) r hmem)) (of_decide_eq_true hr)
  exact ⟨ht,fun n hl hu => target_of_good (by omega : 1 ≤ s.x) hl.le hu (hg n hl hu) hweight⟩

theorem weight_tick {i s t : ℕ} (hs : weightBound i = s) (h : s+term (i+1)=t) :
    weightBound (i+1) = t := by rw [weightBound,hs,h]

theorem weight_at {a b d w : ℕ} (h : cutoff a b=d) (hw : weightBound d=w) :
    weightBound (cutoff a b) ≤ w := by rw [h,hw]

end GoldbachPrimeBlocks
