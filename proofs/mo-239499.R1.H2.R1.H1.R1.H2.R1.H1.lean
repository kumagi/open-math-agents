import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Finite exponent case of @bigdegenenergy's Aurifeuillean reduction.
-- All numerical certificates below are checked by the kernel.
namespace Aurifeuillean150

def factors (xs : List ℕ) : Prop := ∀ p ∈ xs, Nat.Prime p

theorem nil : factors [] := by simp [factors]

theorem cons {p : ℕ} {xs : List ℕ} (a : p.Prime) (b : factors xs) :
    factors (p :: xs) := by
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact a
  · exact b q h

theorem divisor {xs : List ℕ} {q : ℕ} (fs : factors xs) (hq : q.Prime)
    (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (fs x (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun p hp => fs p (List.mem_cons_of_mem _ hp)) h))

/-- Binary modular powering. Only the exponent is truncated by the fuel. -/
def mp (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e =>
    if e = 0 then 1 else
    let x := mp a m t (e / 2)
    (x * x * (if e % 2 = 0 then 1 else a)) % m

theorem mp_spec (a m t e : ℕ) (h : e < 2^t) :
    (mp a m t e : ZMod m) = (a : ZMod m)^e := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, mp]
  | succ t ih =>
    rw [pow_succ] at h
    rw [mp]
    split
    · next he => simp [he]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ (by omega), ← pow_add]
    split
    · next he =>
        rw [Nat.cast_one, mul_one, show e/2 + e/2 = e by omega]
    · next he =>
        rw [← pow_succ, show e/2 + e/2 + 1 = e by omega]

def unitPower (a m e : ℕ) : Bool := mp a m 150 e % m == 1 % m

theorem unit_iff (a m e : ℕ) (h : e < 2^150) :
    unitPower a m e = true ↔ (a : ZMod m)^e = 1 := by
  rw [← mp_spec a m 150 e h, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff']
  exact beq_iff_eq

theorem certify (p a : ℕ) {xs : List ℕ} (fs : factors xs)
    (check : (decide (p < 2^150) && (p - 1 == xs.prod) && unitPower a p (p-1) &&
      xs.all (fun q => !unitPower a p ((p-1)/q))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true'] at check
  obtain ⟨⟨⟨h, e⟩, pow⟩, quot⟩ := check
  apply lucas_primality p (a : ZMod p) ((unit_iff _ _ _ (by omega)).mp pow)
  intro q hq hd he
  have hb := Nat.div_le_self (p-1) q
  have hfalse := quot q (divisor fs hq (e ▸ hd))
  have htrue := (unit_iff a p ((p-1)/q) (by omega)).mpr he
  simp [hfalse] at htrue


theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p31 : Nat.Prime 31 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p43 : Nat.Prime 43 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p53 : Nat.Prime 53 := by norm_num
theorem p59 : Nat.Prime 59 := by norm_num
theorem p61 : Nat.Prime 61 := by norm_num
theorem p67 : Nat.Prime 67 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p73 : Nat.Prime 73 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p83 : Nat.Prime 83 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p101 : Nat.Prime 101 := by norm_num
theorem p103 : Nat.Prime 103 := by norm_num
theorem p107 : Nat.Prime 107 := by norm_num
theorem p109 : Nat.Prime 109 := by norm_num
theorem p113 : Nat.Prime 113 := by norm_num
theorem p127 : Nat.Prime 127 := by norm_num
theorem p131 : Nat.Prime 131 := by norm_num
theorem p137 : Nat.Prime 137 := by norm_num
theorem p139 : Nat.Prime 139 := by norm_num
theorem p149 : Nat.Prime 149 := by norm_num
theorem p151 : Nat.Prime 151 := by norm_num
theorem p157 : Nat.Prime 157 := by norm_num
theorem p163 : Nat.Prime 163 := by norm_num
theorem p167 : Nat.Prime 167 := by norm_num
theorem p173 : Nat.Prime 173 := by norm_num
theorem p181 : Nat.Prime 181 := by norm_num
theorem p193 : Nat.Prime 193 := by norm_num
theorem p197 : Nat.Prime 197 := by norm_num
theorem p211 : Nat.Prime 211 := by norm_num
theorem p223 : Nat.Prime 223 := by norm_num
theorem p229 : Nat.Prime 229 := by norm_num
theorem p239 : Nat.Prime 239 := by norm_num
theorem p241 : Nat.Prime 241 := by norm_num
theorem p251 : Nat.Prime 251 := by norm_num
theorem p257 : Nat.Prime 257 := by norm_num
theorem p269 : Nat.Prime 269 := by norm_num
theorem p277 : Nat.Prime 277 := by norm_num
theorem p281 : Nat.Prime 281 := by norm_num
theorem p293 : Nat.Prime 293 := by norm_num
theorem p307 : Nat.Prime 307 := by norm_num
theorem p311 : Nat.Prime 311 := by norm_num
theorem p313 : Nat.Prime 313 := by norm_num
theorem p317 : Nat.Prime 317 := by norm_num
theorem p331 : Nat.Prime 331 := by norm_num
theorem p337 : Nat.Prime 337 := by norm_num
theorem p349 : Nat.Prime 349 := by norm_num
theorem p353 : Nat.Prime 353 := by norm_num
theorem p373 : Nat.Prime 373 := by norm_num
theorem p379 : Nat.Prime 379 := by norm_num
theorem p389 : Nat.Prime 389 := by norm_num
theorem p439 : Nat.Prime 439 := by norm_num
theorem p443 : Nat.Prime 443 := by norm_num
theorem p457 : Nat.Prime 457 := by norm_num
theorem p463 : Nat.Prime 463 := by norm_num
theorem p467 : Nat.Prime 467 := by norm_num
theorem p509 : Nat.Prime 509 := by norm_num
theorem p557 : Nat.Prime 557 := by norm_num
theorem p577 : Nat.Prime 577 := by norm_num
theorem p593 : Nat.Prime 593 := by norm_num
theorem p677 : Nat.Prime 677 := by norm_num
theorem p691 : Nat.Prime 691 := by norm_num
theorem p727 : Nat.Prime 727 := by norm_num
theorem p733 : Nat.Prime 733 := by norm_num
theorem p739 : Nat.Prime 739 := by norm_num
theorem p769 : Nat.Prime 769 := by norm_num
theorem p929 : Nat.Prime 929 := by norm_num
theorem p971 : Nat.Prime 971 := by norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1613 : Nat.Prime 1613 :=
  certify 1613 3 (cons p2 (cons p2 (cons p13 (cons p31 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p525313 : Nat.Prime 525313 :=
  certify 525313 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p19 nil)))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14449 : Nat.Prime 14449 :=
  certify 14449 22 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1429 : Nat.Prime 1429 :=
  certify 1429 6 (cons p2 (cons p2 (cons p3 (cons p7 (cons p17 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5581 : Nat.Prime 5581 :=
  certify 5581 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p31 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p384773 : Nat.Prime 384773 :=
  certify 384773 3 (cons p2 (cons p2 (cons p29 (cons p31 (cons p107 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p49477 : Nat.Prime 49477 :=
  certify 49477 11 (cons p2 (cons p2 (cons p3 (cons p7 (cons p19 (cons p31 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8681 : Nat.Prime 8681 :=
  certify 8681 15 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p31 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2503 : Nat.Prime 2503 :=
  certify 2503 3 (cons p2 (cons p3 (cons p3 (cons p139 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p184481113 : Nat.Prime 184481113 :=
  certify 184481113 15 (cons p2 (cons p2 (cons p2 (cons p3 (cons p37 (cons p83 (cons p2503 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p231769777 : Nat.Prime 231769777 :=
  certify 231769777 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p37 (cons p103 (cons p181 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1249 : Nat.Prime 1249 :=
  certify 1249 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p13 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3121 : Nat.Prime 3121 :=
  certify 3121 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p13 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p21841 : Nat.Prime 21841 :=
  certify 21841 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p13 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5419 : Nat.Prime 5419 :=
  certify 5419 3 (cons p2 (cons p3 (cons p3 (cons p7 (cons p43 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1759217765581 : Nat.Prime 1759217765581 :=
  certify 1759217765581 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p11 (cons p31 (cons p41 (cons p43 (cons p5419 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p101653 : Nat.Prime 101653 :=
  certify 101653 5 (cons p2 (cons p2 (cons p3 (cons p43 (cons p197 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p500177 : Nat.Prime 500177 :=
  certify 500177 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p43 (cons p727 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p148471 : Nat.Prime 148471 :=
  certify 148471 3 (cons p2 (cons p3 (cons p5 (cons p7 (cons p7 (cons p101 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4981857697937 : Nat.Prime 4981857697937 :=
  certify 4981857697937 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p7 (cons p127 (cons p337 (cons p148471 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p281651 : Nat.Prime 281651 :=
  certify 281651 6 (cons p2 (cons p5 (cons p5 (cons p43 (cons p131 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19707683773 : Nat.Prime 19707683773 :=
  certify 19707683773 5 (cons p2 (cons p2 (cons p3 (cons p7 (cons p7 (cons p7 (cons p17 (cons p281651 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p131101 : Nat.Prime 131101 :=
  certify 131101 17 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p19 (cons p23 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p160969 : Nat.Prime 160969 :=
  certify 160969 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p19 (cons p353 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p174763 : Nat.Prime 174763 :=
  certify 174763 17 (cons p2 (cons p3 (cons p3 (cons p7 (cons p19 (cons p73 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p275415303169 : Nat.Prime 275415303169 :=
  certify 275415303169 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p19 (cons p174763 nil)))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1709 : Nat.Prime 1709 :=
  certify 1709 3 (cons p2 (cons p2 (cons p7 (cons p61 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12973 : Nat.Prime 12973 :=
  certify 12973 14 (cons p2 (cons p2 (cons p3 (cons p23 (cons p47 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38767 : Nat.Prime 38767 :=
  certify 38767 5 (cons p2 (cons p3 (cons p7 (cons p13 (cons p71 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p368140581013 : Nat.Prime 368140581013 :=
  certify 368140581013 6 (cons p2 (cons p2 (cons p3 (cons p61 (cons p12973 (cons p38767 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3456749 : Nat.Prime 3456749 :=
  certify 3456749 3 (cons p2 (cons p2 (cons p31 (cons p61 (cons p457 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1049 : Nat.Prime 1049 :=
  certify 1049 3 (cons p2 (cons p2 (cons p2 (cons p131 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3461 : Nat.Prime 3461 :=
  certify 3461 2 (cons p2 (cons p2 (cons p5 (cons p173 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p667055378149 : Nat.Prime 667055378149 :=
  certify 667055378149 6 (cons p2 (cons p2 (cons p3 (cons p61 (cons p251 (cons p1049 (cons p3461 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1951 : Nat.Prime 1951 :=
  certify 1951 3 (cons p2 (cons p3 (cons p5 (cons p5 (cons p13 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p42875177 : Nat.Prime 42875177 :=
  certify 42875177 3 (cons p2 (cons p2 (cons p2 (cons p41 (cons p67 (cons p1951 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p83761 : Nat.Prime 83761 :=
  certify 83761 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p349 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2559066073 : Nat.Prime 2559066073 :=
  certify 2559066073 15 (cons p2 (cons p2 (cons p2 (cons p3 (cons p19 (cons p67 (cons p83761 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15152453 : Nat.Prime 15152453 :=
  certify 15152453 11 (cons p2 (cons p2 (cons p7 (cons p41 (cons p67 (cons p197 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2371 : Nat.Prime 2371 :=
  certify 2371 2 (cons p2 (cons p3 (cons p5 (cons p79 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5303 : Nat.Prime 5303 :=
  certify 5303 5 (cons p2 (cons p11 (cons p241 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10607 : Nat.Prime 10607 :=
  certify 10607 5 (cons p2 (cons p5303 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9739278030221 : Nat.Prime 9739278030221 :=
  certify 9739278030221 3 (cons p2 (cons p2 (cons p5 (cons p17 (cons p17 (cons p67 (cons p2371 (cons p10607 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  certify 9444732965601851473921 23 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p7 (cons p13 (cons p19 (cons p37 (cons p73 (cons p109 nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9929 : Nat.Prime 9929 :=
  certify 9929 3 (cons p2 (cons p2 (cons p2 (cons p17 (cons p73 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p109097 : Nat.Prime 109097 :=
  certify 109097 3 (cons p2 (cons p2 (cons p2 (cons p13 (cons p1049 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2621 : Nat.Prime 2621 :=
  certify 2621 2 (cons p2 (cons p2 (cons p5 (cons p131 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15727 : Nat.Prime 15727 :=
  certify 15727 3 (cons p2 (cons p3 (cons p2621 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p649301712182209 : Nat.Prime 649301712182209 :=
  certify 649301712182209 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p73 (cons p109097 (cons p15727 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8191 : Nat.Prime 8191 :=
  certify 8191 17 (cons p2 (cons p3 (cons p3 (cons p5 (cons p7 (cons p13 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p121369 : Nat.Prime 121369 :=
  certify 121369 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p13 (cons p389 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  certify 604462909806215075725313 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p79 (cons p8191 (cons p121369 nil)))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5233 : Nat.Prime 5233 :=
  certify 5233 10 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p109 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p916978591 : Nat.Prime 916978591 :=
  certify 916978591 11 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p11 (cons p59 (cons p5233 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12503 : Nat.Prime 12503 :=
  certify 12503 5 (cons p2 (cons p7 (cons p19 (cons p47 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p36558773 : Nat.Prime 36558773 :=
  certify 36558773 2 (cons p2 (cons p2 (cons p17 (cons p43 (cons p12503 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p381364611866507317969 : Nat.Prime 381364611866507317969 :=
  certify 381364611866507317969 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p79 (cons p916978591 (cons p36558773 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1093 : Nat.Prime 1093 :=
  certify 1093 5 (cons p2 (cons p2 (cons p3 (cons p7 (cons p13 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1543 : Nat.Prime 1543 :=
  certify 1543 5 (cons p2 (cons p3 (cons p257 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2953 : Nat.Prime 2953 :=
  certify 2953 13 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p41 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p593627 : Nat.Prime 593627 :=
  certify 593627 2 (cons p2 (cons p11 (cons p11 (cons p11 (cons p223 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8861085190774909 : Nat.Prime 8861085190774909 :=
  certify 8861085190774909 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p13 (cons p1543 (cons p2953 (cons p593627 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4733 : Nat.Prime 4733 :=
  certify 4733 5 (cons p2 (cons p2 (cons p7 (cons p13 (cons p13 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p109717 : Nat.Prime 109717 :=
  certify 109717 5 (cons p2 (cons p2 (cons p3 (cons p41 (cons p223 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p658303 : Nat.Prime 658303 :=
  certify 658303 6 (cons p2 (cons p3 (cons p109717 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2852249 : Nat.Prime 2852249 :=
  certify 2852249 3 (cons p2 (cons p2 (cons p2 (cons p7 (cons p31 (cons p31 (cons p53 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5704499 : Nat.Prime 5704499 :=
  certify 5704499 2 (cons p2 (cons p2852249 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p556338525912325157 : Nat.Prime 556338525912325157 :=
  certify 556338525912325157 3 (cons p2 (cons p2 (cons p7 (cons p11 (cons p13 (cons p37 (cons p658303 (cons p5704499 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p715827883 : Nat.Prime 715827883 :=
  certify 715827883 5 (cons p2 (cons p3 (cons p7 (cons p11 (cons p31 (cons p151 (cons p331 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4611545283086450689 : Nat.Prime 4611545283086450689 :=
  certify 4611545283086450689 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p31 (cons p151 (cons p715827883 nil))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25173179 : Nat.Prime 25173179 :=
  certify 25173179 2 (cons p2 (cons p23 (cons p31 (cons p127 (cons p139 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2539 : Nat.Prime 2539 :=
  certify 2539 2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p47 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25391 : Nat.Prime 25391 :=
  certify 25391 7 (cons p2 (cons p5 (cons p2539 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p951088215727633 : Nat.Prime 951088215727633 :=
  certify 951088215727633 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p31 (cons p25173179 (cons p25391 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4657 : Nat.Prime 4657 :=
  certify 4657 15 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p97 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4027 : Nat.Prime 4027 :=
  certify 4027 3 (cons p2 (cons p3 (cons p11 (cons p61 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p185243 : Nat.Prime 185243 :=
  certify 185243 2 (cons p2 (cons p23 (cons p4027 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4959325597 : Nat.Prime 4959325597 :=
  certify 4959325597 6 (cons p2 (cons p2 (cons p3 (cons p23 (cons p97 (cons p185243 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p855739 : Nat.Prime 855739 :=
  certify 855739 2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p13 (cons p23 (cons p53 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p568210697 : Nat.Prime 568210697 :=
  certify 568210697 3 (cons p2 (cons p2 (cons p2 (cons p83 (cons p855739 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17637260034881 : Nat.Prime 17637260034881 :=
  certify 17637260034881 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p97 (cons p568210697 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5821 : Nat.Prime 5821 :=
  certify 5821 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p97 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3881 : Nat.Prime 3881 :=
  certify 3881 13 (cons p2 (cons p2 (cons p2 (cons p5 (cons p97 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3555339061 : Nat.Prime 3555339061 :=
  certify 3555339061 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p7 (cons p7 (cons p13 (cons p97 (cons p137 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1483 : Nat.Prime 1483 :=
  certify 1483 2 (cons p2 (cons p3 (cons p13 (cons p19 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14831 : Nat.Prime 14831 :=
  certify 14831 11 (cons p2 (cons p5 (cons p1483 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p34283 : Nat.Prime 34283 :=
  certify 34283 2 (cons p2 (cons p61 (cons p281 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p68567 : Nat.Prime 68567 :=
  certify 68567 5 (cons p2 (cons p34283 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p394563864677 : Nat.Prime 394563864677 :=
  certify 394563864677 3 (cons p2 (cons p2 (cons p97 (cons p14831 (cons p68567 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p41201 : Nat.Prime 41201 :=
  certify 41201 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p103 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1973 : Nat.Prime 1973 :=
  certify 1973 2 (cons p2 (cons p2 (cons p17 (cons p29 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3947 : Nat.Prime 3947 :=
  certify 3947 2 (cons p2 (cons p1973 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p78941 : Nat.Prime 78941 :=
  certify 78941 2 (cons p2 (cons p2 (cons p5 (cons p3947 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p631529 : Nat.Prime 631529 :=
  certify 631529 3 (cons p2 (cons p2 (cons p2 (cons p78941 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p520379897 : Nat.Prime 520379897 :=
  certify 520379897 3 (cons p2 (cons p2 (cons p2 (cons p103 (cons p631529 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2801 : Nat.Prime 2801 :=
  certify 2801 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p7 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3851 : Nat.Prime 3851 :=
  certify 3851 2 (cons p2 (cons p5 (cons p5 (cons p7 (cons p11 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7703 : Nat.Prime 7703 :=
  certify 7703 5 (cons p2 (cons p3851 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p107843 : Nat.Prime 107843 :=
  certify 107843 2 (cons p2 (cons p7 (cons p7703 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p215687 : Nat.Prime 215687 :=
  certify 215687 5 (cons p2 (cons p107843 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1725497 : Nat.Prime 1725497 :=
  certify 1725497 3 (cons p2 (cons p2 (cons p2 (cons p215687 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5364759977671 : Nat.Prime 5364759977671 :=
  certify 5364759977671 6 (cons p2 (cons p3 (cons p5 (cons p37 (cons p2801 (cons p1725497 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p473000157711296729 : Nat.Prime 473000157711296729 :=
  certify 473000157711296729 3 (cons p2 (cons p2 (cons p2 (cons p103 (cons p107 (cons p5364759977671 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17325013 : Nat.Prime 17325013 :=
  certify 17325013 7 (cons p2 (cons p2 (cons p3 (cons p103 (cons p107 (cons p131 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p162917 : Nat.Prime 162917 :=
  certify 162917 2 (cons p2 (cons p2 (cons p13 (cons p13 (cons p241 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1163 : Nat.Prime 1163 :=
  certify 1163 5 (cons p2 (cons p7 (cons p83 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p311570027 : Nat.Prime 311570027 :=
  certify 311570027 2 (cons p2 (cons p29 (cons p31 (cons p149 (cons p1163 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7390441040441 : Nat.Prime 7390441040441 :=
  certify 7390441040441 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p593 (cons p311570027 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14780882080883 : Nat.Prime 14780882080883 :=
  certify 14780882080883 2 (cons p2 (cons p7390441040441 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p117070097457656623005977 : Nat.Prime 117070097457656623005977 :=
  certify 117070097457656623005977 3 (cons p2 (cons p2 (cons p2 (cons p59 (cons p103 (cons p162917 (cons p14780882080883 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7433 : Nat.Prime 7433 :=
  certify 7433 3 (cons p2 (cons p2 (cons p2 (cons p929 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p74323515777853 : Nat.Prime 74323515777853 :=
  certify 74323515777853 5 (cons p2 (cons p2 (cons p3 (cons p11 (cons p19 (cons p79 (cons p109 (cons p463 (cons p7433 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p51521 : Nat.Prime 51521 :=
  certify 51521 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p23 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p46531191151 : Nat.Prime 46531191151 :=
  certify 46531191151 6 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p5 (cons p5 (cons p223 (cons p51521 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4746181497403 : Nat.Prime 4746181497403 :=
  certify 4746181497403 3 (cons p2 (cons p3 (cons p17 (cons p46531191151 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1746518852140345553 : Nat.Prime 1746518852140345553 :=
  certify 1746518852140345553 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p109 (cons p211 (cons p4746181497403 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5669 : Nat.Prime 5669 :=
  certify 5669 3 (cons p2 (cons p2 (cons p13 (cons p109 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5659 : Nat.Prime 5659 :=
  certify 5659 2 (cons p2 (cons p3 (cons p23 (cons p41 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p101863 : Nat.Prime 101863 :=
  certify 101863 3 (cons p2 (cons p3 (cons p3 (cons p5659 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p666184021 : Nat.Prime 666184021 :=
  certify 666184021 7 (cons p2 (cons p2 (cons p3 (cons p5 (cons p109 (cons p101863 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3631 : Nat.Prime 3631 :=
  certify 3631 15 (cons p2 (cons p3 (cons p5 (cons p11 (cons p11 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p210599 : Nat.Prime 210599 :=
  certify 210599 7 (cons p2 (cons p29 (cons p3631 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2753 : Nat.Prime 2753 :=
  certify 2753 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p16519 : Nat.Prime 16519 :=
  certify 16519 3 (cons p2 (cons p3 (cons p2753 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p32575469 : Nat.Prime 32575469 :=
  certify 32575469 2 (cons p2 (cons p2 (cons p17 (cons p29 (cons p16519 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p82324334351173 : Nat.Prime 82324334351173 :=
  certify 82324334351173 5 (cons p2 (cons p2 (cons p3 (cons p210599 (cons p32575469 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3457622042749267 : Nat.Prime 3457622042749267 :=
  certify 3457622042749267 2 (cons p2 (cons p3 (cons p7 (cons p82324334351173 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p171857646012809566969 : Nat.Prime 171857646012809566969 :=
  certify 171857646012809566969 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p19 (cons p109 (cons p3457622042749267 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3691 : Nat.Prime 3691 :=
  certify 3691 2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p41 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p302663 : Nat.Prime 302663 :=
  certify 302663 5 (cons p2 (cons p41 (cons p3691 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2713 : Nat.Prime 2713 :=
  certify 2713 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p113 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p182821 : Nat.Prime 182821 :=
  certify 182821 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p11 (cons p277 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19839734921 : Nat.Prime 19839734921 :=
  certify 19839734921 11 (cons p2 (cons p2 (cons p2 (cons p5 (cons p2713 (cons p182821 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1453030298001690873541 : Nat.Prime 1453030298001690873541 :=
  certify 1453030298001690873541 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p37 (cons p109 (cons p302663 (cons p19839734921 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3109 : Nat.Prime 3109 :=
  certify 3109 6 (cons p2 (cons p2 (cons p3 (cons p7 (cons p37 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p39367 : Nat.Prime 39367 :=
  certify 39367 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1574681 : Nat.Prime 1574681 :=
  certify 1574681 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p39367 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1398316729 : Nat.Prime 1398316729 :=
  certify 1398316729 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p37 (cons p1574681 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1979 : Nat.Prime 1979 :=
  certify 1979 2 (cons p2 (cons p23 (cons p43 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4345052821 : Nat.Prime 4345052821 :=
  certify 4345052821 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p23 (cons p37 (cons p43 (cons p1979 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p26417 : Nat.Prime 26417 :=
  certify 26417 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p13 (cons p127 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2683 : Nat.Prime 2683 :=
  certify 2683 2 (cons p2 (cons p3 (cons p3 (cons p149 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p140385293 : Nat.Prime 140385293 :=
  certify 140385293 3 (cons p2 (cons p2 (cons p103 (cons p127 (cons p2683 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2153 : Nat.Prime 2153 :=
  certify 2153 3 (cons p2 (cons p2 (cons p2 (cons p269 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17852677 : Nat.Prime 17852677 :=
  certify 17852677 2 (cons p2 (cons p2 (cons p3 (cons p691 (cons p2153 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p178526771 : Nat.Prime 178526771 :=
  certify 178526771 2 (cons p2 (cons p5 (cons p17852677 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1071160627 : Nat.Prime 1071160627 :=
  certify 1071160627 2 (cons p2 (cons p3 (cons p178526771 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1223 : Nat.Prime 1223 :=
  certify 1223 5 (cons p2 (cons p13 (cons p47 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2447 : Nat.Prime 2447 :=
  certify 2447 5 (cons p2 (cons p1223 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p53090113 : Nat.Prime 53090113 :=
  certify 53090113 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p113 (cons p2447 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p530901131 : Nat.Prime 530901131 :=
  certify 530901131 2 (cons p2 (cons p5 (cons p53090113 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1061802263 : Nat.Prime 1061802263 :=
  certify 1061802263 5 (cons p2 (cons p530901131 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p29571380222412571427 : Nat.Prime 29571380222412571427 :=
  certify 29571380222412571427 2 (cons p2 (cons p13 (cons p1071160627 (cons p1061802263 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p90133566917913517709497 : Nat.Prime 90133566917913517709497 :=
  certify 90133566917913517709497 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p127 (cons p29571380222412571427 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18797 : Nat.Prime 18797 :=
  certify 18797 3 (cons p2 (cons p2 (cons p37 (cons p127 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p72118729 : Nat.Prime 72118729 :=
  certify 72118729 13 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p11 (cons p127 (cons p239 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12697 : Nat.Prime 12697 :=
  certify 12697 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p23 (cons p23 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p50789 : Nat.Prime 50789 :=
  certify 50789 2 (cons p2 (cons p2 (cons p12697 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8988357880501 : Nat.Prime 8988357880501 :=
  certify 8988357880501 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p5 (cons p127 (cons p929 (cons p50789 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6947 : Nat.Prime 6947 :=
  certify 6947 2 (cons p2 (cons p23 (cons p151 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2792688414613 : Nat.Prime 2792688414613 :=
  certify 2792688414613 5 (cons p2 (cons p2 (cons p3 (cons p31 (cons p67 (cons p127 (cons p127 (cons p6947 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1381 : Nat.Prime 1381 :=
  certify 1381 2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p23 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1066133 : Nat.Prime 1066133 :=
  certify 1066133 2 (cons p2 (cons p2 (cons p193 (cons p1381 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6396799 : Nat.Prime 6396799 :=
  certify 6396799 3 (cons p2 (cons p3 (cons p1066133 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p36721157293049 : Nat.Prime 36721157293049 :=
  certify 36721157293049 3 (cons p2 (cons p2 (cons p2 (cons p739 (cons p971 (cons p6396799 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5951631966296685834686149 : Nat.Prime 5951631966296685834686149 :=
  certify 5951631966296685834686149 10 (cons p2 (cons p2 (cons p3 (cons p3 (cons p43 (cons p139 (cons p139 (cons p5419 (cons p36721157293049 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p46957 : Nat.Prime 46957 :=
  certify 46957 5 (cons p2 (cons p2 (cons p3 (cons p7 (cons p13 (cons p43 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17029 : Nat.Prime 17029 :=
  certify 17029 10 (cons p2 (cons p2 (cons p3 (cons p3 (cons p11 (cons p43 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2239 : Nat.Prime 2239 :=
  certify 2239 3 (cons p2 (cons p3 (cons p373 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1061959 : Nat.Prime 1061959 :=
  certify 1061959 3 (cons p2 (cons p3 (cons p379 (cons p467 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p23439624889459 : Nat.Prime 23439624889459 :=
  certify 23439624889459 11 (cons p2 (cons p3 (cons p31 (cons p53 (cons p2239 (cons p1061959 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p96758771543686753 : Nat.Prime 96758771543686753 :=
  certify 96758771543686753 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p43 (cons p23439624889459 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1597 : Nat.Prime 1597 :=
  certify 1597 11 (cons p2 (cons p2 (cons p3 (cons p7 (cons p19 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2741 : Nat.Prime 2741 :=
  certify 2741 2 (cons p2 (cons p2 (cons p5 (cons p137 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5690317 : Nat.Prime 5690317 :=
  certify 5690317 2 (cons p2 (cons p2 (cons p3 (cons p173 (cons p2741 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p65699 : Nat.Prime 65699 :=
  certify 65699 2 (cons p2 (cons p107 (cons p307 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15767761 : Nat.Prime 15767761 :=
  certify 15767761 19 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p65699 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p52837 : Nat.Prime 52837 :=
  certify 52837 2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p17 (cons p37 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p136319461 : Nat.Prime 136319461 :=
  certify 136319461 2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p43 (cons p52837 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 :=
  certify 449329386292232535250647435097 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p17 (cons p19 (cons p677 (cons p5690317 (cons p15767761 (cons p136319461 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2129 : Nat.Prime 2129 :=
  certify 2129 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p19 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3617 : Nat.Prime 3617 :=
  certify 3617 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p113 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10733 : Nat.Prime 10733 :=
  certify 10733 2 (cons p2 (cons p2 (cons p2683 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p679253585011429 : Nat.Prime 679253585011429 :=
  certify 679253585011429 6 (cons p2 (cons p2 (cons p3 (cons p7 (cons p19 (cons p19 (cons p577 (cons p3617 (cons p10733 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1715373901 : Nat.Prime 1715373901 :=
  certify 1715373901 2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p101 (cons p113 (cons p167 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p126848469231149 : Nat.Prime 126848469231149 :=
  certify 126848469231149 3 (cons p2 (cons p2 (cons p7 (cons p19 (cons p139 (cons p1715373901 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1408349 : Nat.Prime 1408349 :=
  certify 1408349 3 (cons p2 (cons p2 (cons p17 (cons p139 (cons p149 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p213641 : Nat.Prime 213641 :=
  certify 213641 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p7 (cons p109 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p492717674609 : Nat.Prime 492717674609 :=
  certify 492717674609 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p17 (cons p61 (cons p139 (cons p213641 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p442243 : Nat.Prime 442243 :=
  certify 442243 5 (cons p2 (cons p3 (cons p3 (cons p79 (cons p311 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15736774913 : Nat.Prime 15736774913 :=
  certify 15736774913 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p139 (cons p442243 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p653651 : Nat.Prime 653651 :=
  certify 653651 2 (cons p2 (cons p5 (cons p5 (cons p17 (cons p769 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12763660054721 : Nat.Prime 12763660054721 :=
  certify 12763660054721 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p139 (cons p439 (cons p653651 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p506797 : Nat.Prime 506797 :=
  certify 506797 2 (cons p2 (cons p2 (cons p3 (cons p157 (cons p269 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p127681 : Nat.Prime 127681 :=
  certify 127681 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p19 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5569 : Nat.Prime 5569 :=
  certify 5569 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p29 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p22277 : Nat.Prime 22277 :=
  certify 22277 2 (cons p2 (cons p2 (cons p5569 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p22754797097 : Nat.Prime 22754797097 :=
  certify 22754797097 3 (cons p2 (cons p2 (cons p2 (cons p127681 (cons p22277 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2089 : Nat.Prime 2089 :=
  certify 2089 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p29 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p55511 : Nat.Prime 55511 :=
  certify 55511 11 (cons p2 (cons p5 (cons p7 (cons p13 (cons p61 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p16301 : Nat.Prime 16301 :=
  certify 16301 2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p163 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p32603 : Nat.Prime 32603 :=
  certify 32603 2 (cons p2 (cons p16301 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p211183720451069147 : Nat.Prime 211183720451069147 :=
  certify 211183720451069147 2 (cons p2 (cons p11 (cons p2089 (cons p2539 (cons p55511 (cons p32603 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2956572086314968059 : Nat.Prime 2956572086314968059 :=
  certify 2956572086314968059 2 (cons p2 (cons p7 (cons p211183720451069147 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 :=
  certify 4440229063165570528694341031719 11 (cons p2 (cons p3 (cons p11 (cons p22754797097 (cons p2956572086314968059 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 :=
  certify 1251163891299967635860272509229764287909 3 (cons p2 (cons p2 (cons p139 (cons p506797 (cons p4440229063165570528694341031719 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p540961 : Nat.Prime 540961 :=
  certify 540961 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p7 (cons p23 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p39937 : Nat.Prime 39937 :=
  certify 39937 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p13 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1916977 : Nat.Prime 1916977 :=
  certify 1916977 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p39937 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2423 : Nat.Prime 2423 :=
  certify 2423 5 (cons p2 (cons p7 (cons p173 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p47581 : Nat.Prime 47581 :=
  certify 47581 2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p13 (cons p61 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2997507839 : Nat.Prime 2997507839 :=
  certify 2997507839 7 (cons p2 (cons p13 (cons p2423 (cons p47581 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p40544859693521152369 : Nat.Prime 40544859693521152369 :=
  certify 40544859693521152369 61 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p7 (cons p1916977 (cons p2997507839 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p635263 : Nat.Prime 635263 :=
  certify 635263 5 (cons p2 (cons p3 (cons p239 (cons p443 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18061 : Nat.Prime 18061 :=
  certify 18061 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p43 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5051 : Nat.Prime 5051 :=
  certify 5051 2 (cons p2 (cons p5 (cons p5 (cons p101 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10103 : Nat.Prime 10103 :=
  certify 10103 5 (cons p2 (cons p5051 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p364940567 : Nat.Prime 364940567 :=
  certify 364940567 5 (cons p2 (cons p18061 (cons p10103 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17059410504738323992180849 : Nat.Prime 17059410504738323992180849 :=
  certify 17059410504738323992180849 37 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p7 (cons p17 (cons p43 (cons p127 (cons p337 (cons p635263 (cons p364940567 nil))))))))))))) (by decide +kernel)

/-- Both signs are allowed independently, so pool the factors of the two branches. -/
def covered (d : ℕ) : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → 100 < p → p < q →
    p ∣ (2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
    q ∣ (2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) →
    p * q ≠ 4 + n ^ 2

def separated (ks : List ℕ) (p q : ℕ) : Bool :=
  decide (p ≤ 100) || decide (q ≤ p) ||
    ks.any fun k => decide (4 + k*k < p*q) && decide (p*q < 4 + (k+1)*(k+1))

theorem cover (d : ℕ) (ks : List ℕ) {xs : List ℕ} (fs : factors xs)
    (cert : (((2 ^ d - 2 ^ ((d + 1) / 2) + 1) * (2 ^ d + 2 ^ ((d + 1) / 2) + 1) == xs.prod) &&
      xs.all (fun p => xs.all (separated ks p))) = true) : covered d := by
  intro p q n hp hq hp' hlt hpd hqd he
  simp only [Bool.and_eq_true] at cert
  obtain ⟨prod, all⟩ := cert
  rw [beq_iff_eq.mp prod] at hpd hqd
  have hc := List.all_eq_true.mp (List.all_eq_true.mp all p (divisor fs hp hpd)) q
    (divisor fs hq hqd)
  simp only [separated, decide_eq_false (not_le.mpr hp'), decide_eq_false (not_le.mpr hlt),
    Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨k, _, hlo, hhi⟩ := hc
  rcases le_or_gt n k with hn | hn
  · have := Nat.mul_le_mul hn hn
    rw [sq] at he
    omega
  · have := Nat.mul_le_mul (show k+1 ≤ n from hn) (show k+1 ≤ n from hn)
    rw [sq] at he
    omega

def forbidden : List ℕ := [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149]

def sieve : List ℕ := (List.range 151).filter fun d =>
  decide (13 ≤ d) && (d % 2 == 1) && !(d % 9 == 0) &&
    forbidden.all (fun r => !(d % r == 0))

theorem survives {d : ℕ} (lo : 13 ≤ d) (hi : d ≤ 150) (odd : d % 2 = 1)
    (nine : ¬ 9 ∣ d) (good : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) : d ∈ sieve := by
  have hf : factors forbidden := by
    unfold forbidden
    exact (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) nil))))))))))))))))))
  have hr : forbidden.all (fun r => !(r == 3) && !(r % 3 == 1)) = true := by decide +kernel
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    beq_eq_false_iff_ne]
  refine ⟨⟨⟨lo, odd⟩, fun h => nine (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩
  intro r hmem hdiv
  have bad := List.all_eq_true.mp hr r hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at bad
  exact (good r (hf r hmem) (Nat.dvd_of_mod_eq_zero hdiv)).elim bad.1 bad.2


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c13 : covered 13 :=
  cover 13 [503]
    (cons p5 (cons p1613 (cons p53 (cons p157 nil)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c19 : covered 19 :=
  cover 19 [323, 10967, 15494]
    (cons p5 (cons p229 (cons p457 (cons p525313 nil)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c21 : covered 21 :=
  cover 21 [401, 1277, 4543]
    (cons p5 (cons p29 (cons p14449 (cons p13 (cons p113 (cons p1429 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c31 : covered 31 :=
  cover 31 [6960, 16617, 20724, 46340, 57794, 137976]
    (cons p5581 (cons p384773 (cons p5 (cons p49477 (cons p8681 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c37 : covered 37 :=
  cover 37 [297, 165794, 185832, 330752, 370728, 206778012]
    (cons p5 (cons p149 (cons p184481113 (cons p593 (cons p231769777 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c39 : covered 39 :=
  cover 39 [221, 442, 503, 625, 699, 710, 988, 1419, 1851, 1974, 2243, 2614, 5222, 5935, 8256]
    (cons p13 (cons p13 (cons p53 (cons p157 (cons p313 (cons p1249 (cons p5 (cons p1613 (cons p3121 (cons p21841 nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c43 : covered 43 :=
  cover 43 [4193, 9302, 225487, 17445477, 422882682, 938040651]
    (cons p5 (cons p1759217765581 (cons p173 (cons p101653 (cons p500177 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c49 : covered 49 :=
  cover 49 [149, 1492303, 1970384, 23726565, 31327718, 313338277446]
    (cons p113 (cons p4981857697937 (cons p5 (cons p29 (cons p197 (cons p19707683773 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c57 : covered 57 :=
  cover 57 [323, 5479, 6071, 7740, 8576, 10967, 15494, 145269, 262429, 290790, 7941668, 11218947, 190019003, 210554805, 380367242]
    (cons p13 (cons p131101 (cons p160969 (cons p525313 (cons p5 (cons p229 (cons p457 (cons p275415303169 nil)))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c61 : covered 61 :=
  cover 61 [1119, 50336, 76860, 16427021, 22112249, 25082907, 33763851, 1128082259, 1518500250, 495550355140]
    (cons p5 (cons p733 (cons p1709 (cons p368140581013 (cons p3456749 (cons p667055378149 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c67 : covered 67 :=
  cover 67 [63843, 107393, 829691, 25488509, 51184624, 196916551, 331240714, 12148002000, 20434609597, 157871644010]
    (cons p5 (cons p269 (cons p42875177 (cons p2559066073 (cons p15152453 (cons p9739278030221 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c73 : covered 73 :=
  cover 73 [1705, 436171298, 2539077923, 1663522395076, 9683839817730, 2476384720851958943]
    (cons p9444732965601851473921 (cons p5 (cons p293 (cons p9929 (cons p649301712182209 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c79 : covered 79 :=
  cover 79 [347696105761, 13842497694006, 15182910227816893488260]
    (cons p604462909806215075725313 (cons p5 (cons p317 (cons p381364611866507317969 nil)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c91 : covered 91 :=
  cover 91 [133, 351, 414, 426, 503, 731, 862, 1327, 2274, 2763, 1000651101, 1179487335, 3112099952, 3780599213, 6476072591, 7928824214, 9345862644, 24659237798, 29956202067, 51314230415, 70212271527271124]
    (cons p5 (cons p29 (cons p1093 (cons p1093 (cons p1613 (cons p8861085190774909 (cons p53 (cons p113 (cons p157 (cons p4733 (cons p556338525912325157 nil))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c93 : covered 93 :=
  cover 93 [1442, 1799, 4295, 6960, 11979, 16617, 20724, 46340, 57794, 137976, 595613888, 2303914784, 2873394647, 6859809884, 19129899791, 41474165339, 160427660410, 200082044677, 477666647329, 1332065356207, 66226779893317133]
    (cons p5 (cons p49477 (cons p8681 (cons p4611545283086450689 (cons p13 (cons p373 (cons p5581 (cons p384773 (cons p951088215727633 nil))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c97 : covered 97 :=
  cover 97 [1228, 1345, 1504, 4251, 4753, 5206, 1176021, 1388948, 3714602, 4069055, 4387156, 4549244, 4805786, 5372916, 12388920, 39131858, 42865882, 47924484, 82830514, 261629903, 286595045, 320416121, 4199057514, 37454082823, 44235400684, 250412538685, 295751441504, 2637996490080]
    (cons p389 (cons p4657 (cons p4959325597 (cons p17637260034881 (cons p5 (cons p5821 (cons p3881 (cons p3555339061 (cons p394563864677 nil))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c103 : covered 103 :=
  cover 103 [844871, 4630353, 94950452, 139599711668, 2862644560777, 15688842320285, 69450738551529, 1424163249197636, 7805185792586574, 235317178635025413478]
    (cons p41201 (cons p520379897 (cons p473000157711296729 (cons p5 (cons p17325013 (cons p117070097457656623005977 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c109 : covered 109 :=
  cover 109 [1943346, 649107087, 99503846020, 222515479451, 987046602368, 34110159068394, 338361962490478, 11393305993581085, 113017982927398450, 17324913236314749249]
    (cons p5 (cons p74323515777853 (cons p1746518852140345553 (cons p5669 (cons p666184021 (cons p171857646012809566969 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c111 : covered 111 :=
  cover 111 [297, 680, 1357, 165794, 185832, 330752, 370728, 456452, 757332, 804619, 848865, 910605, 1605184, 2085033, 3675427, 206778012, 507900606, 569286884, 895310102, 1003519767, 2464905687, 465297232317, 928249409757, 2125434354781, 517741872556270, 580317592480268, 1425411019123824, 2512666590562846]
    (cons p13 (cons p593 (cons p231769777 (cons p1453030298001690873541 (cons p5 (cons p149 (cons p3109 (cons p1398316729 (cons p184481113 (cons p4345052821 nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c127 : covered 127 :=
  cover 127 [3093, 3666, 22283, 191594, 267312, 1164309, 1380275, 1624445, 1925761, 37702498, 67639294, 100620121, 229116049, 271614524, 411040342, 487283747, 14191727835, 19800312657, 25460340652, 35522292361, 5010157973484, 6773328986637, 41161154713589, 48796090389195, 2549572177122344, 3557165613364999, 501712037028615296, 900084860723860968]
    (cons p509 (cons p26417 (cons p140385293 (cons p90133566917913517709497 (cons p5 (cons p18797 (cons p72118729 (cons p8988357880501 (cons p2792688414613 nil))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c129 : covered 129 :=
  cover 129 [1716, 2850, 4193, 9302, 28277, 41605, 69089, 92290, 153254, 225487, 17445477, 173082983, 287415359, 422882682, 938040651, 4091364989, 40591934181, 67405501521, 99175699663, 219992072753, 32087884476377, 318355682773319, 412576962366352, 528649961923193, 777818259151813, 1725360664326846, 3235771421053858858, 758862700189569339426]
    (cons p13 (cons p173 (cons p101653 (cons p500177 (cons p5951631966296685834686149 (cons p5 (cons p46957 (cons p17029 (cons p1759217765581 (cons p96758771543686753 nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c133 : covered 133 :=
  cover 133 [160, 227, 323, 424, 490, 604, 698, 854, 986, 1843, 7704, 10967, 15494, 28964, 33442, 119724170, 170435616, 240769081, 277048109, 394397098, 450085553, 519673350, 557152482, 1041521951, 1202551821, 8163035582, 18889699269, 293534116379118, 7125603178049018, 10143787727516839, 14329812613413696, 26787665630074886, 30929310749128617, 485838005822240660, 7549618853408516410664, 17470220275943408744532]
    (cons p5 (cons p29 (cons p229 (cons p457 (cons p1597 (cons p449329386292232535250647435097 (cons p113 (cons p2129 (cons p525313 (cons p679253585011429 (cons p126848469231149 nil))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c139 : covered 139 :=
  cover 139 [28008, 2960639, 16566343, 84317012, 148871996, 833017673, 4239774507, 88055591196, 448172785147, 2507764124008, 834804340821298061591, 41977082022794511055777, 4437260927268171103728056, 24828825245590410325566818, 126370212397125788050592821]
    (cons p5 (cons p1408349 (cons p492717674609 (cons p15736774913 (cons p12763660054721 (cons p557 (cons p1251163891299967635860272509229764287909 nil))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c147 : covered 147 :=
  cover 147 [149, 401, 530, 1277, 1687, 4543, 7818, 10323, 27803, 88410, 1492303, 1970384, 5306814, 16874724, 23726565, 31327718, 84374609, 103252546, 268296220, 1641642690, 67687289392, 89371904755, 240704392361, 313338277446, 765397071925, 4683288144526, 43905732963195, 57971578117500, 156134229467055, 496479025118850, 893893323311326, 3037840641978072, 14212273617403513, 579828826104029780, 9218869537275052575, 26299646487525192781310]
    (cons p5 (cons p29 (cons p197 (cons p14449 (cons p540961 (cons p19707683773 (cons p40544859693521152369 (cons p13 (cons p113 (cons p1429 (cons p4981857697937 (cons p17059410504738323992180849 nil)))))))))))) (by decide +kernel)

theorem checked : ∀ d ∈ sieve, covered d := by
  have enumeration : sieve = [13, 19, 21, 31, 37, 39, 43, 49, 57, 61, 67, 73, 79, 91, 93, 97, 103, 109, 111, 127, 129, 133, 139, 147] := by decide +kernel
  rw [enumeration]
  intro d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c13
  · exact c19
  · exact c21
  · exact c31
  · exact c37
  · exact c39
  · exact c43
  · exact c49
  · exact c57
  · exact c61
  · exact c67
  · exact c73
  · exact c79
  · exact c91
  · exact c93
  · exact c97
  · exact c103
  · exact c109
  · exact c111
  · exact c127
  · exact c129
  · exact c133
  · exact c139
  · exact c147

end Aurifeuillean150

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d lo hi odd nine good p q n hp hq hp' hlt _ _ _ _ _ hpd hqd _
  apply Aurifeuillean150.checked d (Aurifeuillean150.survives lo hi odd nine good) p q n hp hq hp' hlt
  · exact hp.dvd_mul.mpr hpd
  · exact hq.dvd_mul.mpr hqd

