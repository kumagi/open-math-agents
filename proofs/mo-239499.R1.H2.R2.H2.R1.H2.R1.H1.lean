import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Finite exponent case of @bigdegenenergy's Aurifeuillean reduction.
-- All numerical certificates below are checked by the kernel.
namespace Aurifeuillean247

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

def unitPower (a m e : ℕ) : Bool := mp a m 247 e % m == 1 % m

theorem unit_iff (a m e : ℕ) (h : e < 2^247) :
    unitPower a m e = true ↔ (a : ZMod m)^e = 1 := by
  rw [← mp_spec a m 247 e h, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff']
  exact beq_iff_eq

theorem certify (p a : ℕ) {xs : List ℕ} (fs : factors xs)
    (check : (decide (p < 2^247) && (p - 1 == xs.prod) && unitPower a p (p-1) &&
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
theorem p89 : Nat.Prime 89 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p101 : Nat.Prime 101 := by norm_num
theorem p103 : Nat.Prime 103 := by norm_num
theorem p107 : Nat.Prime 107 := by norm_num
theorem p109 : Nat.Prime 109 := by norm_num
theorem p113 : Nat.Prime 113 := by norm_num
theorem p131 : Nat.Prime 131 := by norm_num
theorem p137 : Nat.Prime 137 := by norm_num
theorem p139 : Nat.Prime 139 := by norm_num
theorem p149 : Nat.Prime 149 := by norm_num
theorem p151 : Nat.Prime 151 := by norm_num
theorem p157 : Nat.Prime 157 := by norm_num
theorem p163 : Nat.Prime 163 := by norm_num
theorem p167 : Nat.Prime 167 := by norm_num
theorem p173 : Nat.Prime 173 := by norm_num
theorem p179 : Nat.Prime 179 := by norm_num
theorem p181 : Nat.Prime 181 := by norm_num
theorem p191 : Nat.Prime 191 := by norm_num
theorem p193 : Nat.Prime 193 := by norm_num
theorem p197 : Nat.Prime 197 := by norm_num
theorem p199 : Nat.Prime 199 := by norm_num
theorem p211 : Nat.Prime 211 := by norm_num
theorem p223 : Nat.Prime 223 := by norm_num
theorem p227 : Nat.Prime 227 := by norm_num
theorem p229 : Nat.Prime 229 := by norm_num
theorem p233 : Nat.Prime 233 := by norm_num
theorem p239 : Nat.Prime 239 := by norm_num
theorem p241 : Nat.Prime 241 := by norm_num
theorem p251 : Nat.Prime 251 := by norm_num
theorem p257 : Nat.Prime 257 := by norm_num
theorem p269 : Nat.Prime 269 := by norm_num
theorem p277 : Nat.Prime 277 := by norm_num
theorem p281 : Nat.Prime 281 := by norm_num
theorem p283 : Nat.Prime 283 := by norm_num
theorem p293 : Nat.Prime 293 := by norm_num
theorem p307 : Nat.Prime 307 := by norm_num
theorem p313 : Nat.Prime 313 := by norm_num
theorem p317 : Nat.Prime 317 := by norm_num
theorem p331 : Nat.Prime 331 := by norm_num
theorem p337 : Nat.Prime 337 := by norm_num
theorem p347 : Nat.Prime 347 := by norm_num
theorem p349 : Nat.Prime 349 := by norm_num
theorem p359 : Nat.Prime 359 := by norm_num
theorem p367 : Nat.Prime 367 := by norm_num
theorem p373 : Nat.Prime 373 := by norm_num
theorem p379 : Nat.Prime 379 := by norm_num
theorem p389 : Nat.Prime 389 := by norm_num
theorem p401 : Nat.Prime 401 := by norm_num
theorem p409 : Nat.Prime 409 := by norm_num
theorem p419 : Nat.Prime 419 := by norm_num
theorem p421 : Nat.Prime 421 := by norm_num
theorem p431 : Nat.Prime 431 := by norm_num
theorem p439 : Nat.Prime 439 := by norm_num
theorem p449 : Nat.Prime 449 := by norm_num
theorem p457 : Nat.Prime 457 := by norm_num
theorem p461 : Nat.Prime 461 := by norm_num
theorem p467 : Nat.Prime 467 := by norm_num
theorem p479 : Nat.Prime 479 := by norm_num
theorem p491 : Nat.Prime 491 := by norm_num
theorem p499 : Nat.Prime 499 := by norm_num
theorem p503 : Nat.Prime 503 := by norm_num
theorem p509 : Nat.Prime 509 := by norm_num
theorem p521 : Nat.Prime 521 := by norm_num
theorem p547 : Nat.Prime 547 := by norm_num
theorem p563 : Nat.Prime 563 := by norm_num
theorem p577 : Nat.Prime 577 := by norm_num
theorem p601 : Nat.Prime 601 := by norm_num
theorem p607 : Nat.Prime 607 := by norm_num
theorem p617 : Nat.Prime 617 := by norm_num
theorem p631 : Nat.Prime 631 := by norm_num
theorem p643 : Nat.Prime 643 := by norm_num
theorem p647 : Nat.Prime 647 := by norm_num
theorem p653 : Nat.Prime 653 := by norm_num
theorem p659 : Nat.Prime 659 := by norm_num
theorem p677 : Nat.Prime 677 := by norm_num
theorem p683 : Nat.Prime 683 := by norm_num
theorem p691 : Nat.Prime 691 := by norm_num
theorem p709 : Nat.Prime 709 := by norm_num
theorem p719 : Nat.Prime 719 := by norm_num
theorem p727 : Nat.Prime 727 := by norm_num
theorem p733 : Nat.Prime 733 := by norm_num
theorem p743 : Nat.Prime 743 := by norm_num
theorem p773 : Nat.Prime 773 := by norm_num
theorem p797 : Nat.Prime 797 := by norm_num
theorem p809 : Nat.Prime 809 := by norm_num
theorem p821 : Nat.Prime 821 := by norm_num
theorem p829 : Nat.Prime 829 := by norm_num
theorem p853 : Nat.Prime 853 := by norm_num
theorem p877 : Nat.Prime 877 := by norm_num
theorem p907 : Nat.Prime 907 := by norm_num
theorem p911 : Nat.Prime 911 := by norm_num
theorem p919 : Nat.Prime 919 := by norm_num
theorem p937 : Nat.Prime 937 := by norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1801 : Nat.Prime 1801 :=
  certify 1801 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p100801 : Nat.Prime 100801 :=
  certify 100801 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p7 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10567201 : Nat.Prime 10567201 :=
  certify 10567201 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p7 (cons p17 (cons p37 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 :=
  certify 2854495385411919762116496381035264358442074113 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p31 (cons p151 (cons p601 (cons p1801 (cons p100801 (cons p10567201 nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p362953 : Nat.Prime 362953 :=
  certify 362953 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p71 (cons p71 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1423 : Nat.Prime 1423 :=
  certify 1423 3 (cons p2 (cons p3 (cons p3 (cons p79 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2309 : Nat.Prime 2309 :=
  certify 2309 2 (cons p2 (cons p2 (cons p577 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1445711081 : Nat.Prime 1445711081 :=
  certify 1445711081 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p11 (cons p1423 (cons p2309 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1049450347964387 : Nat.Prime 1049450347964387 :=
  certify 1049450347964387 2 (cons p2 (cons p362953 (cons p1445711081 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  certify 4373689270176379261201 31 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p23 (cons p151 (cons p1049450347964387 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12606615239 : Nat.Prime 12606615239 :=
  certify 12606615239 11 (cons p2 (cons p7 (cons p7 (cons p23 (cons p107 (cons p167 (cons p313 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2621 : Nat.Prime 2621 :=
  certify 2621 2 (cons p2 (cons p2 (cons p5 (cons p131 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1447 : Nat.Prime 1447 :=
  certify 1447 3 (cons p2 (cons p3 (cons p241 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p327023 : Nat.Prime 327023 :=
  certify 327023 5 (cons p2 (cons p113 (cons p1447 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p654047 : Nat.Prime 654047 :=
  certify 654047 5 (cons p2 (cons p327023 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17142571871 : Nat.Prime 17142571871 :=
  certify 17142571871 17 (cons p2 (cons p5 (cons p2621 (cons p654047 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p130530323901899210670077 : Nat.Prime 130530323901899210670077 :=
  certify 130530323901899210670077 3 (cons p2 (cons p2 (cons p151 (cons p12606615239 (cons p17142571871 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2790467761 : Nat.Prime 2790467761 :=
  certify 2790467761 41 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p103 (cons p157 (cons p719 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2333 : Nat.Prime 2333 :=
  certify 2333 2 (cons p2 (cons p2 (cons p11 (cons p53 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p31393 : Nat.Prime 31393 :=
  certify 31393 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p109 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p22850839129 : Nat.Prime 22850839129 :=
  certify 22850839129 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p13 (cons p2333 (cons p31393 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5941035366826969 : Nat.Prime 5941035366826969 :=
  certify 5941035366826969 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p23 (cons p157 (cons p22850839129 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8293 : Nat.Prime 8293 :=
  certify 8293 2 (cons p2 (cons p2 (cons p3 (cons p691 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2609 : Nat.Prime 2609 :=
  certify 2609 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p163 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p427877 : Nat.Prime 427877 :=
  certify 427877 2 (cons p2 (cons p2 (cons p41 (cons p2609 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1087 : Nat.Prime 1087 :=
  certify 1087 3 (cons p2 (cons p3 (cons p181 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6030677 : Nat.Prime 6030677 :=
  certify 6030677 2 (cons p2 (cons p2 (cons p19 (cons p73 (cons p1087 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p85596630163086389 : Nat.Prime 85596630163086389 :=
  certify 85596630163086389 2 (cons p2 (cons p2 (cons p8293 (cons p427877 (cons p6030677 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2203942033439148343973 : Nat.Prime 2203942033439148343973 :=
  certify 2203942033439148343973 3 (cons p2 (cons p2 (cons p41 (cons p157 (cons p85596630163086389 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1249 : Nat.Prime 1249 :=
  certify 1249 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p13 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1613 : Nat.Prime 1613 :=
  certify 1613 3 (cons p2 (cons p2 (cons p13 (cons p31 nil)))) (by decide +kernel)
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
theorem p182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 :=
  certify 182687704666362864775461208552445184771578920961 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p13 (cons p13 (cons p53 (cons p157 (cons p313 (cons p1249 (cons p1613 (cons p3121 (cons p21841 nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9781 : Nat.Prime 9781 :=
  certify 9781 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p163 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5987 : Nat.Prime 5987 :=
  certify 5987 2 (cons p2 (cons p41 (cons p73 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7807049 : Nat.Prime 7807049 :=
  certify 7807049 3 (cons p2 (cons p2 (cons p2 (cons p163 (cons p5987 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4826612561 : Nat.Prime 4826612561 :=
  certify 4826612561 29 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p11 (cons p11 (cons p19 (cons p23 (cons p163 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p162751 : Nat.Prime 162751 :=
  certify 162751 3 (cons p2 (cons p3 (cons p5 (cons p5 (cons p5 (cons p7 (cons p31 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10531 : Nat.Prime 10531 :=
  certify 10531 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p5 (cons p13 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18439 : Nat.Prime 18439 :=
  certify 18439 3 (cons p2 (cons p3 (cons p7 (cons p439 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p405659 : Nat.Prime 405659 :=
  certify 405659 2 (cons p2 (cons p11 (cons p18439 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p410598520605907 : Nat.Prime 410598520605907 :=
  certify 410598520605907 2 (cons p2 (cons p3 (cons p83 (cons p193 (cons p10531 (cons p405659 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9716134201585679932947173 : Nat.Prime 9716134201585679932947173 :=
  certify 9716134201585679932947173 3 (cons p2 (cons p2 (cons p163 (cons p223 (cons p162751 (cons p410598520605907 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p135433 : Nat.Prime 135433 :=
  certify 135433 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p11 (cons p19 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p87211 : Nat.Prime 87211 :=
  certify 87211 13 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p17 (cons p19 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3229 : Nat.Prime 3229 :=
  certify 3229 6 (cons p2 (cons p2 (cons p3 (cons p269 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p272010961 : Nat.Prime 272010961 :=
  certify 272010961 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p5 (cons p13 (cons p3229 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 :=
  certify 11692013098647223345629483497433542615764159168513 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p19 (cons p163 (cons p135433 (cons p87211 (cons p272010961 nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p30553 : Nat.Prime 30553 :=
  certify 30553 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p19 (cons p67 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1038803 : Nat.Prime 1038803 :=
  certify 1038803 2 (cons p2 (cons p17 (cons p30553 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p286709629 : Nat.Prime 286709629 :=
  certify 286709629 6 (cons p2 (cons p2 (cons p3 (cons p23 (cons p1038803 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p615946323850313 : Nat.Prime 615946323850313 :=
  certify 615946323850313 3 (cons p2 (cons p2 (cons p2 (cons p7 (cons p13 (cons p13 (cons p227 (cons p286709629 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2072617 : Nat.Prime 2072617 :=
  certify 2072617 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p13 (cons p13 (cons p73 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p391960891339 : Nat.Prime 391960891339 :=
  certify 391960891339 2 (cons p2 (cons p3 (cons p43 (cons p733 (cons p2072617 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p65908223878652851 : Nat.Prime 65908223878652851 :=
  certify 65908223878652851 11 (cons p2 (cons p3 (cons p5 (cons p5 (cons p19 (cons p59 (cons p391960891339 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p395449343271917107 : Nat.Prime 395449343271917107 :=
  certify 395449343271917107 3 (cons p2 (cons p3 (cons p65908223878652851 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p80054765051966899141081 : Nat.Prime 80054765051966899141081 :=
  certify 80054765051966899141081 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p241 (cons p395449343271917107 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 :=
  certify 215656329382891550920192462661 3 (cons p2 (cons p2 (cons p5 (cons p13 (cons p13 (cons p797 (cons p80054765051966899141081 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1097 : Nat.Prime 1097 :=
  certify 1097 3 (cons p2 (cons p2 (cons p2 (cons p137 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p180201997 : Nat.Prime 180201997 :=
  certify 180201997 7 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p13 (cons p13 (cons p1097 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p52757 : Nat.Prime 52757 :=
  certify 52757 2 (cons p2 (cons p2 (cons p11 (cons p11 (cons p109 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1259036730797 : Nat.Prime 1259036730797 :=
  certify 1259036730797 3 (cons p2 (cons p2 (cons p13 (cons p13 (cons p43 (cons p821 (cons p52757 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3191 : Nat.Prime 3191 :=
  certify 3191 11 (cons p2 (cons p5 (cons p11 (cons p29 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9679 : Nat.Prime 9679 :=
  certify 9679 3 (cons p2 (cons p3 (cons p1613 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2321986099021 : Nat.Prime 2321986099021 :=
  certify 2321986099021 10 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p179 (cons p3191 (cons p9679 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p23219860990211 : Nat.Prime 23219860990211 :=
  certify 23219860990211 2 (cons p2 (cons p5 (cons p2321986099021 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p190635058729632311 : Nat.Prime 190635058729632311 :=
  certify 190635058729632311 7 (cons p2 (cons p5 (cons p821 (cons p23219860990211 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p408946876729703992293841657 : Nat.Prime 408946876729703992293841657 :=
  certify 408946876729703992293841657 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p11 (cons p11 (cons p13 (cons p13 (cons p31 (cons p47 (cons p190635058729632311 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9413 : Nat.Prime 9413 :=
  certify 9413 3 (cons p2 (cons p2 (cons p13 (cons p181 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p65831 : Nat.Prime 65831 :=
  certify 65831 31 (cons p2 (cons p5 (cons p29 (cons p227 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1316621 : Nat.Prime 1316621 :=
  certify 1316621 3 (cons p2 (cons p2 (cons p5 (cons p65831 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p86896987 : Nat.Prime 86896987 :=
  certify 86896987 2 (cons p2 (cons p3 (cons p11 (cons p1316621 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p347587949 : Nat.Prime 347587949 :=
  certify 347587949 2 (cons p2 (cons p2 (cons p86896987 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p178925762979037 : Nat.Prime 178925762979037 :=
  certify 178925762979037 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p79 (cons p181 (cons p347587949 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p23689 : Nat.Prime 23689 :=
  certify 23689 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p47 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2226767 : Nat.Prime 2226767 :=
  certify 2226767 5 (cons p2 (cons p47 (cons p23689 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p13360603 : Nat.Prime 13360603 :=
  certify 13360603 5 (cons p2 (cons p3 (cons p2226767 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6012271351 : Nat.Prime 6012271351 :=
  certify 6012271351 6 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p13360603 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3830538323149121 : Nat.Prime 3830538323149121 :=
  certify 3830538323149121 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p11 (cons p181 (cons p6012271351 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p37717 : Nat.Prime 37717 :=
  certify 37717 5 (cons p2 (cons p2 (cons p3 (cons p7 (cons p449 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8647 : Nat.Prime 8647 :=
  certify 8647 3 (cons p2 (cons p3 (cons p11 (cons p131 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p30299089 : Nat.Prime 30299089 :=
  certify 30299089 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p73 (cons p8647 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5272041487 : Nat.Prime 5272041487 :=
  certify 5272041487 6 (cons p2 (cons p3 (cons p29 (cons p30299089 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2386147065182149 : Nat.Prime 2386147065182149 :=
  certify 2386147065182149 2 (cons p2 (cons p2 (cons p3 (cons p37717 (cons p5272041487 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p95016376135553173181 : Nat.Prime 95016376135553173181 :=
  certify 95016376135553173181 3 (cons p2 (cons p2 (cons p5 (cons p11 (cons p181 (cons p2386147065182149 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1470213697 : Nat.Prime 1470213697 :=
  certify 1470213697 10 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p29 (cons p67 (cons p563 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p28739737348957 : Nat.Prime 28739737348957 :=
  certify 28739737348957 5 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p181 (cons p1470213697 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2113 : Nat.Prime 2113 :=
  certify 2113 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p11 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2393 : Nat.Prime 2393 :=
  certify 2393 3 (cons p2 (cons p2 (cons p2 (cons p13 (cons p23 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p62219 : Nat.Prime 62219 :=
  certify 62219 2 (cons p2 (cons p13 (cons p2393 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1499 : Nat.Prime 1499 :=
  certify 1499 2 (cons p2 (cons p7 (cons p107 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9227 : Nat.Prime 9227 :=
  certify 9227 2 (cons p2 (cons p7 (cons p659 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p414938191 : Nat.Prime 414938191 :=
  certify 414938191 6 (cons p2 (cons p3 (cons p5 (cons p1499 (cons p9227 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1103 : Nat.Prime 1103 :=
  certify 1103 5 (cons p2 (cons p19 (cons p29 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15443 : Nat.Prime 15443 :=
  certify 15443 2 (cons p2 (cons p7 (cons p1103 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33713 : Nat.Prime 33713 :=
  certify 33713 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p7 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p67427 : Nat.Prime 67427 :=
  certify 67427 2 (cons p2 (cons p33713 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1348541 : Nat.Prime 1348541 :=
  certify 1348541 3 (cons p2 (cons p2 (cons p5 (cons p67427 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2538769 : Nat.Prime 2538769 :=
  certify 2538769 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p227 (cons p233 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10155077 : Nat.Prime 10155077 :=
  certify 10155077 2 (cons p2 (cons p2 (cons p2538769 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1268908473526212307 : Nat.Prime 1268908473526212307 :=
  certify 1268908473526212307 2 (cons p2 (cons p3 (cons p15443 (cons p1348541 (cons p10155077 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p20302535576419396913 : Nat.Prime 20302535576419396913 :=
  certify 20302535576419396913 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p1268908473526212307 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 :=
  certify 106646454159157789533685339377679881781493 3 (cons p2 (cons p2 (cons p7 (cons p19 (cons p181 (cons p2113 (cons p62219 (cons p414938191 (cons p20302535576419396913 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3456749 : Nat.Prime 3456749 :=
  certify 3456749 3 (cons p2 (cons p2 (cons p31 (cons p61 (cons p457 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5080081 : Nat.Prime 5080081 :=
  certify 5080081 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p61 (cons p347 nil)))))))) (by decide +kernel)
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
theorem p1091 : Nat.Prime 1091 :=
  certify 1091 2 (cons p2 (cons p5 (cons p109 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p34913 : Nat.Prime 34913 :=
  certify 34913 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p1091 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4209508589941 : Nat.Prime 4209508589941 :=
  certify 4209508589941 10 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p61 (cons p79 (cons p139 (cons p34913 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p763649 : Nat.Prime 763649 :=
  certify 763649 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p19 (cons p157 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1527299 : Nat.Prime 1527299 :=
  certify 1527299 2 (cons p2 (cons p763649 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p40824702271 : Nat.Prime 40824702271 :=
  certify 40824702271 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p5 (cons p11 (cons p1527299 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19125556519918081 : Nat.Prime 19125556519918081 :=
  certify 19125556519918081 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p61 (cons p40824702271 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1709 : Nat.Prime 1709 :=
  certify 1709 3 (cons p2 (cons p2 (cons p7 (cons p61 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p575251 : Nat.Prime 575251 :=
  certify 575251 3 (cons p2 (cons p3 (cons p5 (cons p5 (cons p5 (cons p13 (cons p59 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12836737570021 : Nat.Prime 12836737570021 :=
  certify 12836737570021 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p7 (cons p13 (cons p61 (cons p67 (cons p575251 nil))))))))) (by decide +kernel)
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
theorem p425521 : Nat.Prime 425521 :=
  certify 425521 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p197 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3001 : Nat.Prime 3001 :=
  certify 3001 14 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p5 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9345738209 : Nat.Prime 9345738209 :=
  certify 9345738209 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p307 (cons p317 (cons p3001 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p414194958733796530899181 : Nat.Prime 414194958733796530899181 :=
  certify 414194958733796530899181 7 (cons p2 (cons p2 (cons p3 (cons p5 (cons p11 (cons p13 (cons p61 (cons p199 (cons p425521 (cons p9345738209 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1481 : Nat.Prime 1481 :=
  certify 1481 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p37 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1181 : Nat.Prime 1181 :=
  certify 1181 7 (cons p2 (cons p2 (cons p5 (cons p59 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p30707 : Nat.Prime 30707 :=
  certify 30707 2 (cons p2 (cons p13 (cons p1181 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1031 : Nat.Prime 1031 :=
  certify 1031 14 (cons p2 (cons p5 (cons p103 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2063 : Nat.Prime 2063 :=
  certify 2063 5 (cons p2 (cons p1031 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4127 : Nat.Prime 4127 :=
  certify 4127 5 (cons p2 (cons p2063 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p198097 : Nat.Prime 198097 :=
  certify 198097 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p4127 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p13074403 : Nat.Prime 13074403 :=
  certify 13074403 2 (cons p2 (cons p3 (cons p11 (cons p198097 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p635283689603233836449 : Nat.Prime 635283689603233836449 :=
  certify 635283689603233836449 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p173 (cons p193 (cons p1481 (cons p30707 (cons p13074403 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1033 : Nat.Prime 1033 :=
  certify 1033 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p43 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1321 : Nat.Prime 1321 :=
  certify 1321 13 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p11 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1667 : Nat.Prime 1667 :=
  certify 1667 2 (cons p2 (cons p7 (cons p7 (cons p17 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p47442821 : Nat.Prime 47442821 :=
  certify 47442821 2 (cons p2 (cons p2 (cons p5 (cons p1423 (cons p1667 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6199 : Nat.Prime 6199 :=
  certify 6199 3 (cons p2 (cons p3 (cons p1033 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7573 : Nat.Prime 7573 :=
  certify 7573 2 (cons p2 (cons p2 (cons p3 (cons p631 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p75731 : Nat.Prime 75731 :=
  certify 75731 2 (cons p2 (cons p5 (cons p7573 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p230972582749 : Nat.Prime 230972582749 :=
  certify 230972582749 6 (cons p2 (cons p2 (cons p3 (cons p41 (cons p6199 (cons p75731 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6467232316973 : Nat.Prime 6467232316973 :=
  certify 6467232316973 2 (cons p2 (cons p2 (cons p7 (cons p230972582749 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4863770008586469148804717 : Nat.Prime 4863770008586469148804717 :=
  certify 4863770008586469148804717 2 (cons p2 (cons p2 (cons p3 (cons p1321 (cons p47442821 (cons p6467232316973 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 :=
  certify 25564774360363212740382247547878573 5 (cons p2 (cons p2 (cons p3 (cons p13 (cons p13 (cons p13 (cons p193 (cons p1033 (cons p4863770008586469148804717 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3089 : Nat.Prime 3089 :=
  certify 3089 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p193 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p148997 : Nat.Prime 148997 :=
  certify 148997 3 (cons p2 (cons p2 (cons p193 (cons p193 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4987 : Nat.Prime 4987 :=
  certify 4987 2 (cons p2 (cons p3 (cons p3 (cons p277 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3007481 : Nat.Prime 3007481 :=
  certify 3007481 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p23 (cons p467 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14402030644704405877 : Nat.Prime 14402030644704405877 :=
  certify 14402030644704405877 6 (cons p2 (cons p2 (cons p3 (cons p17 (cons p29 (cons p29 (cons p29 (cons p193 (cons p4987 (cons p3007481 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15901 : Nat.Prime 15901 :=
  certify 15901 10 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p53 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5024717 : Nat.Prime 5024717 :=
  certify 5024717 2 (cons p2 (cons p2 (cons p79 (cons p15901 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38959 : Nat.Prime 38959 :=
  certify 38959 3 (cons p2 (cons p3 (cons p43 (cons p151 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p47681 : Nat.Prime 47681 :=
  certify 47681 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p149 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p635300595019 : Nat.Prime 635300595019 :=
  certify 635300595019 2 (cons p2 (cons p3 (cons p3 (cons p19 (cons p38959 (cons p47681 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2541202380077 : Nat.Prime 2541202380077 :=
  certify 2541202380077 2 (cons p2 (cons p2 (cons p635300595019 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 :=
  certify 378791300027089635677652285973 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p47 (cons p107 (cons p193 (cons p283 (cons p5024717 (cons p2541202380077 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15073 : Nat.Prime 15073 :=
  certify 15073 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p157 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p60293 : Nat.Prime 60293 :=
  certify 60293 2 (cons p2 (cons p2 (cons p15073 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1802897 : Nat.Prime 1802897 :=
  certify 1802897 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p281 (cons p401 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p230959 : Nat.Prime 230959 :=
  certify 230959 14 (cons p2 (cons p3 (cons p3 (cons p3 (cons p7 (cons p13 (cons p47 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6466853 : Nat.Prime 6466853 :=
  certify 6466853 2 (cons p2 (cons p2 (cons p7 (cons p230959 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1019 : Nat.Prime 1019 :=
  certify 1019 2 (cons p2 (cons p509 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2039 : Nat.Prime 2039 :=
  certify 2039 7 (cons p2 (cons p1019 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4079 : Nat.Prime 4079 :=
  certify 4079 11 (cons p2 (cons p2039 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4258477 : Nat.Prime 4258477 :=
  certify 4258477 13 (cons p2 (cons p2 (cons p3 (cons p3 (cons p29 (cons p4079 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17033909 : Nat.Prime 17033909 :=
  certify 17033909 2 (cons p2 (cons p2 (cons p4258477 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33863411093 : Nat.Prime 33863411093 :=
  certify 33863411093 2 (cons p2 (cons p2 (cons p7 (cons p71 (cons p17033909 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p44090161243087 : Nat.Prime 44090161243087 :=
  certify 44090161243087 3 (cons p2 (cons p3 (cons p7 (cons p31 (cons p33863411093 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1531 : Nat.Prime 1531 :=
  certify 1531 2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p17 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p261259027 : Nat.Prime 261259027 :=
  certify 261259027 2 (cons p2 (cons p3 (cons p7 (cons p17 (cons p239 (cons p1531 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p135905378291239 : Nat.Prime 135905378291239 :=
  certify 135905378291239 13 (cons p2 (cons p3 (cons p181 (cons p479 (cons p261259027 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2051578171773176819980341786115542776977 : Nat.Prime 2051578171773176819980341786115542776977 :=
  certify 2051578171773176819980341786115542776977 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p1103 (cons p6466853 (cons p44090161243087 (cons p135905378291239 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  certify 1008116715344410461444141839610180239223178503751442552629 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p199 (cons p631 (cons p60293 (cons p1802897 (cons p2051578171773176819980341786115542776977 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p534301 : Nat.Prime 534301 :=
  certify 534301 2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p13 (cons p137 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p53430101 : Nat.Prime 53430101 :=
  certify 53430101 2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p534301 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1068602021 : Nat.Prime 1068602021 :=
  certify 1068602021 2 (cons p2 (cons p2 (cons p5 (cons p53430101 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p76554648784441 : Nat.Prime 76554648784441 :=
  certify 76554648784441 23 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p199 (cons p1068602021 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9118819 : Nat.Prime 9118819 :=
  certify 9118819 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p29 (cons p647 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1487 : Nat.Prime 1487 :=
  certify 1487 5 (cons p2 (cons p743 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2677 : Nat.Prime 2677 :=
  certify 2677 2 (cons p2 (cons p2 (cons p3 (cons p223 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3307 : Nat.Prime 3307 :=
  certify 3307 2 (cons p2 (cons p3 (cons p19 (cons p29 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p743638477 : Nat.Prime 743638477 :=
  certify 743638477 2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p2677 (cons p3307 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p530713 : Nat.Prime 530713 :=
  certify 530713 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p7 (cons p13 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p35252080313 : Nat.Prime 35252080313 :=
  certify 35252080313 3 (cons p2 (cons p2 (cons p2 (cons p19 (cons p19 (cons p23 (cons p530713 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p70504160627 : Nat.Prime 70504160627 :=
  certify 70504160627 2 (cons p2 (cons p35252080313 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17301770188172462876071 : Nat.Prime 17301770188172462876071 :=
  certify 17301770188172462876071 3 (cons p2 (cons p3 (cons p5 (cons p11 (cons p743638477 (cons p70504160627 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3387313230643507469385836187821 : Nat.Prime 3387313230643507469385836187821 :=
  certify 3387313230643507469385836187821 3 (cons p2 (cons p2 (cons p5 (cons p29 (cons p227 (cons p1487 (cons p17301770188172462876071 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 :=
  certify 2099073106303095025303885460879717918033130293 3 (cons p2 (cons p2 (cons p59 (cons p199 (cons p1447 (cons p9118819 (cons p3387313230643507469385836187821 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3217 : Nat.Prime 3217 :=
  certify 3217 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p67 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p192961 : Nat.Prime 192961 :=
  certify 192961 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p67 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15152453 : Nat.Prime 15152453 :=
  certify 15152453 11 (cons p2 (cons p2 (cons p7 (cons p41 (cons p67 (cons p197 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1361 : Nat.Prime 1361 :=
  certify 1361 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p17 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p133379 : Nat.Prime 133379 :=
  certify 133379 2 (cons p2 (cons p7 (cons p7 (cons p1361 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p214473433 : Nat.Prime 214473433 :=
  certify 214473433 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p67 (cons p133379 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p71848008781 : Nat.Prime 71848008781 :=
  certify 71848008781 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p67 (cons p83 (cons p349 (cons p617 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p47189 : Nat.Prime 47189 :=
  certify 47189 2 (cons p2 (cons p2 (cons p47 (cons p251 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p94379 : Nat.Prime 94379 :=
  certify 94379 2 (cons p2 (cons p47189 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p175132692529 : Nat.Prime 175132692529 :=
  certify 175132692529 26 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p67 (cons p577 (cons p94379 nil)))))))) (by decide +kernel)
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
theorem p10453 : Nat.Prime 10453 :=
  certify 10453 5 (cons p2 (cons p2 (cons p3 (cons p13 (cons p67 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p132661 : Nat.Prime 132661 :=
  certify 132661 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p11 (cons p67 nil))))))) (by decide +kernel)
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
theorem p1831 : Nat.Prime 1831 :=
  certify 1831 3 (cons p2 (cons p3 (cons p5 (cons p61 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p13331 : Nat.Prime 13331 :=
  certify 13331 2 (cons p2 (cons p5 (cons p31 (cons p43 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1999651 : Nat.Prime 1999651 :=
  certify 1999651 2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p13331 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1741 : Nat.Prime 1741 :=
  certify 1741 2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p29 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1909463 : Nat.Prime 1909463 :=
  certify 1909463 5 (cons p2 (cons p19 (cons p109 (cons p461 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p35510974636607 : Nat.Prime 35510974636607 :=
  certify 35510974636607 5 (cons p2 (cons p7 (cons p7 (cons p109 (cons p1741 (cons p1909463 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p115978843163158463 : Nat.Prime 115978843163158463 :=
  certify 115978843163158463 5 (cons p2 (cons p23 (cons p71 (cons p35510974636607 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15704900959651293774270521395753 : Nat.Prime 15704900959651293774270521395753 :=
  certify 15704900959651293774270521395753 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p23 (cons p67 (cons p1831 (cons p1999651 (cons p115978843163158463 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p95110361 : Nat.Prime 95110361 :=
  certify 95110361 3 (cons p2 (cons p2 (cons p2 (cons p5 (cons p59 (cons p191 (cons p211 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2768417 : Nat.Prime 2768417 :=
  certify 2768417 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p17 (cons p727 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15569577209 : Nat.Prime 15569577209 :=
  certify 15569577209 3 (cons p2 (cons p2 (cons p2 (cons p19 (cons p37 (cons p2768417 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p41477353684777 : Nat.Prime 41477353684777 :=
  certify 41477353684777 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p37 (cons p15569577209 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p165909414739109 : Nat.Prime 165909414739109 :=
  certify 165909414739109 2 (cons p2 (cons p2 (cons p41477353684777 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2089 : Nat.Prime 2089 :=
  certify 2089 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p29 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3761 : Nat.Prime 3761 :=
  certify 3761 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p47 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p88873 : Nat.Prime 88873 :=
  certify 88873 15 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p23 (cons p23 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25405167164356129 : Nat.Prime 25405167164356129 :=
  certify 25405167164356129 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p379 (cons p2089 (cons p3761 (cons p88873 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p50891 : Nat.Prime 50891 :=
  certify 50891 2 (cons p2 (cons p5 (cons p7 (cons p727 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5297 : Nat.Prime 5297 :=
  certify 5297 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p331 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p137723 : Nat.Prime 137723 :=
  certify 137723 2 (cons p2 (cons p13 (cons p5297 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1823 : Nat.Prime 1823 :=
  certify 1823 5 (cons p2 (cons p911 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p229699 : Nat.Prime 229699 :=
  certify 229699 3 (cons p2 (cons p3 (cons p3 (cons p7 (cons p1823 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2028509793035342821 : Nat.Prime 2028509793035342821 :=
  certify 2028509793035342821 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p7 (cons p50891 (cons p137723 (cons p229699 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6920400848110359047653995057624941367485834954585997077 : Nat.Prime 6920400848110359047653995057624941367485834954585997077 :=
  certify 6920400848110359047653995057624941367485834954585997077 3 (cons p2 (cons p2 (cons p7 (cons p137 (cons p211 (cons p165909414739109 (cons p25405167164356129 (cons p2028509793035342821 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2699 : Nat.Prime 2699 :=
  certify 2699 2 (cons p2 (cons p19 (cons p71 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5399 : Nat.Prime 5399 :=
  certify 5399 7 (cons p2 (cons p2699 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1093308299 : Nat.Prime 1093308299 :=
  certify 1093308299 2 (cons p2 (cons p19 (cons p73 (cons p73 (cons p5399 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18455044087121 : Nat.Prime 18455044087121 :=
  certify 18455044087121 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p211 (cons p1093308299 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1931 : Nat.Prime 1931 :=
  certify 1931 2 (cons p2 (cons p5 (cons p193 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p50207 : Nat.Prime 50207 :=
  certify 50207 5 (cons p2 (cons p13 (cons p1931 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p59043433 : Nat.Prime 59043433 :=
  certify 59043433 10 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p7 (cons p50207 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p236173733 : Nat.Prime 236173733 :=
  certify 236173733 2 (cons p2 (cons p2 (cons p59043433 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p283880827067 : Nat.Prime 283880827067 :=
  certify 283880827067 2 (cons p2 (cons p601 (cons p236173733 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p185993 : Nat.Prime 185993 :=
  certify 185993 3 (cons p2 (cons p2 (cons p2 (cons p67 (cons p347 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p135059 : Nat.Prime 135059 :=
  certify 135059 2 (cons p2 (cons p7 (cons p11 (cons p877 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4019204573921 : Nat.Prime 4019204573921 :=
  certify 4019204573921 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p185993 (cons p135059 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p93463 : Nat.Prime 93463 :=
  certify 93463 3 (cons p2 (cons p3 (cons p37 (cons p421 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p30282013 : Nat.Prime 30282013 :=
  certify 30282013 2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p93463 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8089 : Nat.Prime 8089 :=
  certify 8089 17 (cons p2 (cons p2 (cons p2 (cons p3 (cons p337 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p67979 : Nat.Prime 67979 :=
  certify 67979 2 (cons p2 (cons p41 (cons p829 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14296935407 : Nat.Prime 14296935407 :=
  certify 14296935407 5 (cons p2 (cons p13 (cons p8089 (cons p67979 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p865879967709868583 : Nat.Prime 865879967709868583 :=
  certify 865879967709868583 5 (cons p2 (cons p30282013 (cons p14296935407 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p348083747019367170367 : Nat.Prime 348083747019367170367 :=
  certify 348083747019367170367 3 (cons p2 (cons p3 (cons p67 (cons p865879967709868583 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p178325724886188112393573476458482965256782477560753 : Nat.Prime 178325724886188112393573476458482965256782477560753 :=
  certify 178325724886188112393573476458482965256782477560753 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p19 (cons p211 (cons p283880827067 (cons p4019204573921 (cons p348083747019367170367 nil)))))))))) (by decide +kernel)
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
theorem p2851 : Nat.Prime 2851 :=
  certify 2851 2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p19 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1327 : Nat.Prime 1327 :=
  certify 1327 3 (cons p2 (cons p3 (cons p13 (cons p17 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1323169 : Nat.Prime 1323169 :=
  certify 1323169 29 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p11 (cons p179 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1297 : Nat.Prime 1297 :=
  certify 1297 10 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5189 : Nat.Prime 5189 :=
  certify 5189 2 (cons p2 (cons p2 (cons p1297 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4981441 : Nat.Prime 4981441 :=
  certify 4981441 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5189 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p23669 : Nat.Prime 23669 :=
  certify 23669 2 (cons p2 (cons p2 (cons p61 (cons p97 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p11467 : Nat.Prime 11467 :=
  certify 11467 5 (cons p2 (cons p3 (cons p3 (cons p7 (cons p7 (cons p13 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p45869 : Nat.Prime 45869 :=
  certify 45869 2 (cons p2 (cons p2 (cons p11467 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p108107 : Nat.Prime 108107 :=
  certify 108107 2 (cons p2 (cons p191 (cons p283 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2347377800752541 : Nat.Prime 2347377800752541 :=
  certify 2347377800752541 3 (cons p2 (cons p2 (cons p5 (cons p23669 (cons p45869 (cons p108107 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1215941700789816239 : Nat.Prime 1215941700789816239 :=
  certify 1215941700789816239 7 (cons p2 (cons p7 (cons p37 (cons p2347377800752541 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p160424431077002264062096989541127529709 : Nat.Prime 160424431077002264062096989541127529709 :=
  certify 160424431077002264062096989541127529709 2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p419 (cons p1327 (cons p1323169 (cons p4981441 (cons p1215941700789816239 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p257041969786299801620663646656146078006601759 : Nat.Prime 257041969786299801620663646656146078006601759 :=
  certify 257041969786299801620663646656146078006601759 13 (cons p2 (cons p281 (cons p2851 (cons p160424431077002264062096989541127529709 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p867988564747274927163124868127898657976489313137639569 : Nat.Prime 867988564747274927163124868127898657976489313137639569 :=
  certify 867988564747274927163124868127898657976489313137639569 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p19 (cons p31 (cons p113 (cons p151 (cons p257041969786299801620663646656146078006601759 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8681 : Nat.Prime 8681 :=
  certify 8681 15 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p31 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p31249 : Nat.Prime 31249 :=
  certify 31249 23 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p31 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p49477 : Nat.Prime 49477 :=
  certify 49477 11 (cons p2 (cons p2 (cons p3 (cons p7 (cons p19 (cons p31 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5119 : Nat.Prime 5119 :=
  certify 5119 3 (cons p2 (cons p3 (cons p853 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2857 : Nat.Prime 2857 :=
  certify 2857 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p17 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1567 : Nat.Prime 1567 :=
  certify 1567 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p29 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p100497979 : Nat.Prime 100497979 :=
  certify 100497979 2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p509 (cons p1567 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p364204675897 : Nat.Prime 364204675897 :=
  certify 364204675897 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p151 (cons p100497979 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p43702375879584619 : Nat.Prime 43702375879584619 :=
  certify 43702375879584619 2 (cons p2 (cons p3 (cons p7 (cons p2857 (cons p364204675897 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p776729668507005203702993 : Nat.Prime 776729668507005203702993 :=
  certify 776729668507005203702993 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p7 (cons p31 (cons p5119 (cons p43702375879584619 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3767 : Nat.Prime 3767 :=
  certify 3767 5 (cons p2 (cons p7 (cons p269 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p30137 : Nat.Prime 30137 :=
  certify 30137 3 (cons p2 (cons p2 (cons p2 (cons p3767 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1409 : Nat.Prime 1409 :=
  certify 1409 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p11 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15667 : Nat.Prime 15667 :=
  certify 15667 2 (cons p2 (cons p3 (cons p7 (cons p373 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2731 : Nat.Prime 2731 :=
  certify 2731 3 (cons p2 (cons p3 (cons p5 (cons p7 (cons p13 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1556671 : Nat.Prime 1556671 :=
  certify 1556671 6 (cons p2 (cons p3 (cons p5 (cons p19 (cons p2731 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p68726411321627 : Nat.Prime 68726411321627 :=
  certify 68726411321627 2 (cons p2 (cons p1409 (cons p15667 (cons p1556671 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p139335546032913681584758997 : Nat.Prime 139335546032913681584758997 :=
  certify 139335546032913681584758997 12 (cons p2 (cons p2 (cons p7 (cons p17 (cons p31 (cons p47 (cons p97 (cons p30137 (cons p68726411321627 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9929 : Nat.Prime 9929 :=
  certify 9929 3 (cons p2 (cons p2 (cons p2 (cons p17 (cons p73 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1013533 : Nat.Prime 1013533 :=
  certify 1013533 5 (cons p2 (cons p2 (cons p3 (cons p13 (cons p73 (cons p89 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p8629 : Nat.Prime 8629 :=
  certify 8629 6 (cons p2 (cons p2 (cons p3 (cons p719 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p704710824913 : Nat.Prime 704710824913 :=
  certify 704710824913 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p17 (cons p73 (cons p457 (cons p8629 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15727 : Nat.Prime 15727 :=
  certify 15727 3 (cons p2 (cons p3 (cons p2621 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p109097 : Nat.Prime 109097 :=
  certify 109097 3 (cons p2 (cons p2 (cons p2 (cons p13 (cons p1049 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p649301712182209 : Nat.Prime 649301712182209 :=
  certify 649301712182209 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p73 (cons p15727 (cons p109097 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18379321 : Nat.Prime 18379321 :=
  certify 18379321 23 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p103 (cons p1487 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p43558990771 : Nat.Prime 43558990771 :=
  certify 43558990771 15 (cons p2 (cons p3 (cons p5 (cons p79 (cons p18379321 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p312753553735781 : Nat.Prime 312753553735781 :=
  certify 312753553735781 2 (cons p2 (cons p2 (cons p5 (cons p359 (cons p43558990771 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p142406868765525436670617 : Nat.Prime 142406868765525436670617 :=
  certify 142406868765525436670617 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p67 (cons p73 (cons p431 (cons p312753553735781 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p371335727233 : Nat.Prime 371335727233 :=
  certify 371335727233 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p37 (cons p73 (cons p131 (cons p911 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  certify 9444732965601851473921 23 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p7 (cons p13 (cons p19 (cons p37 (cons p73 (cons p109 nil))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6421 : Nat.Prime 6421 :=
  certify 6421 6 (cons p2 (cons p2 (cons p3 (cons p5 (cons p107 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4314913 : Nat.Prime 4314913 :=
  certify 4314913 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p6421 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15137 : Nat.Prime 15137 :=
  certify 15137 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p11 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4603 : Nat.Prime 4603 :=
  certify 4603 2 (cons p2 (cons p3 (cons p13 (cons p59 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p165709 : Nat.Prime 165709 :=
  certify 165709 2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p4603 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19553663 : Nat.Prime 19553663 :=
  certify 19553663 5 (cons p2 (cons p59 (cons p165709 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p911038126645819 : Nat.Prime 911038126645819 :=
  certify 911038126645819 2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p19 (cons p15137 (cons p19553663 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18478609113710122023550126425157 : Nat.Prime 18478609113710122023550126425157 :=
  certify 18478609113710122023550126425157 5 (cons p2 (cons p2 (cons p3 (cons p3 (cons p29 (cons p37 (cons p73 (cons p1667 (cons p4314913 (cons p911038126645819 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p95768689 : Nat.Prime 95768689 :=
  certify 95768689 31 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p23 (cons p223 (cons p389 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2833 : Nat.Prime 2833 :=
  certify 2833 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p59 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33997 : Nat.Prime 33997 :=
  certify 33997 2 (cons p2 (cons p2 (cons p3 (cons p2833 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p39708497 : Nat.Prime 39708497 :=
  certify 39708497 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p73 (cons p33997 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p52016435676012089 : Nat.Prime 52016435676012089 :=
  certify 52016435676012089 3 (cons p2 (cons p2 (cons p2 (cons p17 (cons p47 (cons p223 (cons p919 (cons p39708497 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p54163 : Nat.Prime 54163 :=
  certify 54163 2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p17 (cons p59 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p216653 : Nat.Prime 216653 :=
  certify 216653 2 (cons p2 (cons p2 (cons p54163 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2174593 : Nat.Prime 2174593 :=
  certify 2174593 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p809 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p27647 : Nat.Prime 27647 :=
  certify 27647 5 (cons p2 (cons p23 (cons p601 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p598501 : Nat.Prime 598501 :=
  certify 598501 10 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p5 (cons p7 (cons p19 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10358269974023 : Nat.Prime 10358269974023 :=
  certify 10358269974023 5 (cons p2 (cons p313 (cons p27647 (cons p598501 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2753 : Nat.Prime 2753 :=
  certify 2753 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38543 : Nat.Prime 38543 :=
  certify 38543 5 (cons p2 (cons p7 (cons p2753 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p99719 : Nat.Prime 99719 :=
  certify 99719 7 (cons p2 (cons p73 (cons p683 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p103604561604653 : Nat.Prime 103604561604653 :=
  certify 103604561604653 3 (cons p2 (cons p2 (cons p23 (cons p293 (cons p38543 (cons p99719 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2705981985587527191852752325795076108854553 : Nat.Prime 2705981985587527191852752325795076108854553 :=
  certify 2705981985587527191852752325795076108854553 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p223 (cons p216653 (cons p2174593 (cons p10358269974023 (cons p103604561604653 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p11597 : Nat.Prime 11597 :=
  certify 11597 3 (cons p2 (cons p2 (cons p13 (cons p223 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7321 : Nat.Prime 7321 :=
  certify 7321 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p61 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6530333 : Nat.Prime 6530333 :=
  certify 6530333 3 (cons p2 (cons p2 (cons p223 (cons p7321 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p59797 : Nat.Prime 59797 :=
  certify 59797 2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p11 (cons p151 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p36161 : Nat.Prime 36161 :=
  certify 36161 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p113 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2458949 : Nat.Prime 2458949 :=
  certify 2458949 2 (cons p2 (cons p2 (cons p17 (cons p36161 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6912010464887165201 : Nat.Prime 6912010464887165201 :=
  certify 6912010464887165201 13 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p17 (cons p31 (cons p223 (cons p59797 (cons p2458949 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p22279 : Nat.Prime 22279 :=
  certify 22279 3 (cons p2 (cons p3 (cons p47 (cons p79 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p17041 : Nat.Prime 17041 :=
  certify 17041 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p71 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p374903 : Nat.Prime 374903 :=
  certify 374903 7 (cons p2 (cons p11 (cons p17041 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p173954993 : Nat.Prime 173954993 :=
  certify 173954993 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p29 (cons p374903 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1043729959 : Nat.Prime 1043729959 :=
  certify 1043729959 3 (cons p2 (cons p3 (cons p173954993 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2311 : Nat.Prime 2311 :=
  certify 2311 3 (cons p2 (cons p3 (cons p5 (cons p7 (cons p11 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p27733 : Nat.Prime 27733 :=
  certify 27733 2 (cons p2 (cons p2 (cons p3 (cons p2311 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1717060963 : Nat.Prime 1717060963 :=
  certify 1717060963 3 (cons p2 (cons p3 (cons p17 (cons p607 (cons p27733 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6868243853 : Nat.Prime 6868243853 :=
  certify 6868243853 2 (cons p2 (cons p2 (cons p1717060963 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p27500448387413 : Nat.Prime 27500448387413 :=
  certify 27500448387413 2 (cons p2 (cons p2 (cons p7 (cons p11 (cons p13 (cons p6868243853 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5150313398606574060240971858429891941 : Nat.Prime 5150313398606574060240971858429891941 :=
  certify 5150313398606574060240971858429891941 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p223 (cons p283 (cons p709 (cons p22279 (cons p1043729959 (cons p27500448387413 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2749 : Nat.Prime 2749 :=
  certify 2749 6 (cons p2 (cons p2 (cons p3 (cons p229 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5523481 : Nat.Prime 5523481 :=
  certify 5523481 7 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p67 (cons p229 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19961 : Nat.Prime 19961 :=
  certify 19961 6 (cons p2 (cons p2 (cons p2 (cons p5 (cons p499 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p84948746297 : Nat.Prime 84948746297 :=
  certify 84948746297 3 (cons p2 (cons p2 (cons p2 (cons p23 (cons p101 (cons p229 (cons p19961 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33521 : Nat.Prime 33521 :=
  certify 33521 6 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p419 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p6211454306149 : Nat.Prime 6211454306149 :=
  certify 6211454306149 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p13 (cons p13 (cons p19 (cons p229 (cons p33521 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p25601 : Nat.Prime 25601 :=
  certify 25601 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1993 : Nat.Prime 1993 :=
  certify 1993 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p83 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p67763 : Nat.Prime 67763 :=
  certify 67763 2 (cons p2 (cons p17 (cons p1993 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5623 : Nat.Prime 5623 :=
  certify 5623 5 (cons p2 (cons p3 (cons p937 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p303643 : Nat.Prime 303643 :=
  certify 303643 2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5623 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1214573 : Nat.Prime 1214573 :=
  certify 1214573 2 (cons p2 (cons p2 (cons p303643 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10321 : Nat.Prime 10321 :=
  certify 10321 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p43 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p61927 : Nat.Prime 61927 :=
  certify 61927 3 (cons p2 (cons p3 (cons p10321 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2168311979 : Nat.Prime 2168311979 :=
  certify 2168311979 2 (cons p2 (cons p7 (cons p41 (cons p61 (cons p61927 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p21535805979875847804128272826013997 : Nat.Prime 21535805979875847804128272826013997 :=
  certify 21535805979875847804128272826013997 5 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p13 (cons p181 (cons p229 (cons p25601 (cons p67763 (cons p1214573 (cons p2168311979 nil)))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2963 : Nat.Prime 2963 :=
  certify 2963 2 (cons p2 (cons p1481 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5927 : Nat.Prime 5927 :=
  certify 5927 5 (cons p2 (cons p2963 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p602633653 : Nat.Prime 602633653 :=
  certify 602633653 11 (cons p2 (cons p2 (cons p3 (cons p37 (cons p229 (cons p5927 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3019 : Nat.Prime 3019 :=
  certify 3019 2 (cons p2 (cons p3 (cons p503 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p7221449 : Nat.Prime 7221449 :=
  certify 7221449 3 (cons p2 (cons p2 (cons p2 (cons p13 (cons p23 (cons p3019 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33074236421 : Nat.Prime 33074236421 :=
  certify 33074236421 10 (cons p2 (cons p2 (cons p5 (cons p229 (cons p7221449 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p37423 : Nat.Prime 37423 :=
  certify 37423 6 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p7 (cons p11 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1153 : Nat.Prime 1153 :=
  certify 1153 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p94547 : Nat.Prime 94547 :=
  certify 94547 2 (cons p2 (cons p41 (cons p1153 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p198593 : Nat.Prime 198593 :=
  certify 198593 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p29 (cons p107 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p44185520789894155033573 : Nat.Prime 44185520789894155033573 :=
  certify 44185520789894155033573 5 (cons p2 (cons p2 (cons p3 (cons p7 (cons p7 (cons p229 (cons p467 (cons p37423 (cons p94547 (cons p198593 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5443 : Nat.Prime 5443 :=
  certify 5443 2 (cons p2 (cons p3 (cons p907 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p21773 : Nat.Prime 21773 :=
  certify 21773 2 (cons p2 (cons p2 (cons p5443 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p391679 : Nat.Prime 391679 :=
  certify 391679 7 (cons p2 (cons p7 (cons p101 (cons p277 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p76416449 : Nat.Prime 76416449 :=
  certify 76416449 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p67 (cons p71 (cons p251 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p152832899 : Nat.Prime 152832899 :=
  certify 152832899 2 (cons p2 (cons p76416449 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1222663193 : Nat.Prime 1222663193 :=
  certify 1222663193 3 (cons p2 (cons p2 (cons p2 (cons p152832899 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p70875941522114957 : Nat.Prime 70875941522114957 :=
  certify 70875941522114957 2 (cons p2 (cons p2 (cons p37 (cons p391679 (cons p1222663193 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p979593335915791354913977669 : Nat.Prime 979593335915791354913977669 :=
  certify 979593335915791354913977669 6 (cons p2 (cons p2 (cons p3 (cons p3 (cons p7 (cons p11 (cons p229 (cons p21773 (cons p70875941522114957 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p151681 : Nat.Prime 151681 :=
  certify 151681 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p79 nil)))))))))) (by decide +kernel)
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
theorem p5233 : Nat.Prime 5233 :=
  certify 5233 10 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p109 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p916978591 : Nat.Prime 916978591 :=
  certify 916978591 11 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p11 (cons p59 (cons p5233 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p381364611866507317969 : Nat.Prime 381364611866507317969 :=
  certify 381364611866507317969 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p79 (cons p36558773 (cons p916978591 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3607 : Nat.Prime 3607 :=
  certify 3607 5 (cons p2 (cons p3 (cons p601 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p52543 : Nat.Prime 52543 :=
  certify 52543 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p7 (cons p139 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p847657 : Nat.Prime 847657 :=
  certify 847657 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p61 (cons p193 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p534461301013 : Nat.Prime 534461301013 :=
  certify 534461301013 2 (cons p2 (cons p2 (cons p3 (cons p52543 (cons p847657 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1889 : Nat.Prime 1889 :=
  certify 1889 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p59 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3779 : Nat.Prime 3779 :=
  certify 3779 2 (cons p2 (cons p1889 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p16921 : Nat.Prime 16921 :=
  certify 16921 17 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p47 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5237906129516831 : Nat.Prime 5237906129516831 :=
  certify 5237906129516831 7 (cons p2 (cons p5 (cons p7 (cons p11 (cons p11 (cons p19 (cons p509 (cons p3779 (cons p16921 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p31493903901362243745084560283751 : Nat.Prime 31493903901362243745084560283751 :=
  certify 31493903901362243745084560283751 3 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p5 (cons p5 (cons p534461301013 (cons p5237906129516831 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2408840984250243046611173150925486103064449 : Nat.Prime 2408840984250243046611173150925486103064449 :=
  certify 2408840984250243046611173150925486103064449 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p79 (cons p233 (cons p3607 (cons p31493903901362243745084560283751 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2801 : Nat.Prime 2801 :=
  certify 2801 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p7 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33613 : Nat.Prime 33613 :=
  certify 33613 5 (cons p2 (cons p2 (cons p3 (cons p2801 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p59898367 : Nat.Prime 59898367 :=
  certify 59898367 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p11 (cons p33613 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2755324883 : Nat.Prime 2755324883 :=
  certify 2755324883 2 (cons p2 (cons p23 (cons p59898367 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p797060382154241 : Nat.Prime 797060382154241 :=
  certify 797060382154241 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p113 (cons p2755324883 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p18890331057055511701 : Nat.Prime 18890331057055511701 :=
  certify 18890331057055511701 10 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p79 (cons p797060382154241 nil))))))) (by decide +kernel)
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
theorem p87221 : Nat.Prime 87221 :=
  certify 87221 10 (cons p2 (cons p2 (cons p5 (cons p7 (cons p7 (cons p89 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p174443 : Nat.Prime 174443 :=
  certify 174443 2 (cons p2 (cons p87221 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1046659 : Nat.Prime 1046659 :=
  certify 1046659 2 (cons p2 (cons p3 (cons p174443 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p9936414793317413 : Nat.Prime 9936414793317413 :=
  certify 9936414793317413 2 (cons p2 (cons p2 (cons p31 (cons p241 (cons p491 (cons p647 (cons p1046659 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1487840558911519281039078769 : Nat.Prime 1487840558911519281039078769 :=
  certify 1487840558911519281039078769 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p13 (cons p79 (cons p547 (cons p617 (cons p9936414793317413 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p61681 : Nat.Prime 61681 :=
  certify 61681 29 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p257 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4562284561 : Nat.Prime 4562284561 :=
  certify 4562284561 11 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p17 (cons p19 (cons p229 (cons p257 nil)))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3533694129556768659166595001485837028996511802181406170435598282024550401 : Nat.Prime 3533694129556768659166595001485837028996511802181406170435598282024550401 :=
  certify 3533694129556768659166595001485837028996511802181406170435598282024550401 37 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p5 (cons p7 (cons p11 (cons p13 (cons p17 (cons p31 (cons p41 (cons p61 (cons p151 (cons p241 (cons p331 (cons p1321 (cons p61681 (cons p4562284561 nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2640397 : Nat.Prime 2640397 :=
  certify 2640397 13 (cons p2 (cons p2 (cons p3 (cons p11 (cons p83 (cons p241 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p15594629 : Nat.Prime 15594629 :=
  certify 15594629 10 (cons p2 (cons p2 (cons p7 (cons p241 (cons p2311 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4591 : Nat.Prime 4591 :=
  certify 4591 11 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p17 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p97171 : Nat.Prime 97171 :=
  certify 97171 10 (cons p2 (cons p3 (cons p5 (cons p41 (cons p79 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p76119208744309 : Nat.Prime 76119208744309 :=
  certify 76119208744309 6 (cons p2 (cons p2 (cons p3 (cons p59 (cons p241 (cons p4591 (cons p97171 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p101501 : Nat.Prime 101501 :=
  certify 101501 2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p5 (cons p7 (cons p29 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p29179202164993 : Nat.Prime 29179202164993 :=
  certify 29179202164993 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p11 (cons p19 (cons p199 (cons p101501 nil))))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3929 : Nat.Prime 3929 :=
  certify 3929 3 (cons p2 (cons p2 (cons p2 (cons p491 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1178701 : Nat.Prime 1178701 :=
  certify 1178701 10 (cons p2 (cons p2 (cons p3 (cons p5 (cons p5 (cons p3929 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33003629 : Nat.Prime 33003629 :=
  certify 33003629 2 (cons p2 (cons p2 (cons p7 (cons p1178701 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p10289 : Nat.Prime 10289 :=
  certify 10289 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p643 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4729 : Nat.Prime 4729 :=
  certify 4729 17 (cons p2 (cons p2 (cons p2 (cons p3 (cons p197 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p416153 : Nat.Prime 416153 :=
  certify 416153 3 (cons p2 (cons p2 (cons p2 (cons p11 (cons p4729 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4993837 : Nat.Prime 4993837 :=
  certify 4993837 2 (cons p2 (cons p2 (cons p3 (cons p416153 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1958784140729258329 : Nat.Prime 1958784140729258329 :=
  certify 1958784140729258329 13 (cons p2 (cons p2 (cons p2 (cons p3 (cons p17 (cons p223 (cons p419 (cons p10289 (cons p4993837 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4008113074446158342799508343 : Nat.Prime 4008113074446158342799508343 :=
  certify 4008113074446158342799508343 5 (cons p2 (cons p31 (cons p33003629 (cons p1958784140729258329 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p225486428396474227112409054380791819318562873 : Nat.Prime 225486428396474227112409054380791819318562873 :=
  certify 225486428396474227112409054380791819318562873 3 (cons p2 (cons p2 (cons p2 (cons p241 (cons p29179202164993 (cons p4008113074446158342799508343 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p515737 : Nat.Prime 515737 :=
  certify 515737 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p13 (cons p19 (cons p29 nil)))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p525313 : Nat.Prime 525313 :=
  certify 525313 5 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p19 nil)))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p517129 : Nat.Prime 517129 :=
  certify 517129 11 (cons p2 (cons p2 (cons p2 (cons p3 (cons p29 (cons p743 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p428483201 : Nat.Prime 428483201 :=
  certify 428483201 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p5 (cons p293 (cons p457 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p144709 : Nat.Prime 144709 :=
  certify 144709 7 (cons p2 (cons p2 (cons p3 (cons p31 (cons p389 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p3797 : Nat.Prime 3797 :=
  certify 3797 2 (cons p2 (cons p2 (cons p13 (cons p73 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p12161 : Nat.Prime 12161 :=
  certify 12161 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p19 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p378011 : Nat.Prime 378011 :=
  certify 378011 2 (cons p2 (cons p5 (cons p103 (cons p367 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2268067 : Nat.Prime 2268067 :=
  certify 2268067 2 (cons p2 (cons p3 (cons p378011 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p158764691 : Nat.Prime 158764691 :=
  certify 158764691 2 (cons p2 (cons p5 (cons p7 (cons p2268067 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p205029756450041352518809 : Nat.Prime 205029756450041352518809 :=
  certify 205029756450041352518809 33 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p7 (cons p53 (cons p349 (cons p3797 (cons p12161 (cons p158764691 nil)))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2050297564500413525188091 : Nat.Prime 2050297564500413525188091 :=
  certify 2050297564500413525188091 7 (cons p2 (cons p5 (cons p205029756450041352518809 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p65609522064013232806018913 : Nat.Prime 65609522064013232806018913 :=
  certify 65609522064013232806018913 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2050297564500413525188091 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2314366535572034612234544533098154743897 : Nat.Prime 2314366535572034612234544533098154743897 :=
  certify 2314366535572034612234544533098154743897 10 (cons p2 (cons p2 (cons p2 (cons p3 (cons p17 (cons p229 (cons p2609 (cons p144709 (cons p65609522064013232806018913 nil))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p100319871877063413185018007465640733935158188658416446422313 : Nat.Prime 100319871877063413185018007465640733935158188658416446422313 :=
  certify 100319871877063413185018007465640733935158188658416446422313 5 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p11 (cons p13 (cons p19 (cons p517129 (cons p428483201 (cons p2314366535572034612234544533098154743897 nil))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p104729 : Nat.Prime 104729 :=
  certify 104729 12 (cons p2 (cons p2 (cons p2 (cons p13 (cons p19 (cons p53 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2671 : Nat.Prime 2671 :=
  certify 2671 7 (cons p2 (cons p3 (cons p5 (cons p89 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p2638949 : Nat.Prime 2638949 :=
  certify 2638949 3 (cons p2 (cons p2 (cons p13 (cons p19 (cons p2671 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5074623361 : Nat.Prime 5074623361 :=
  certify 5074623361 7 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p5 (cons p19 (cons p89 (cons p521 nil))))))))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p531455155350809 : Nat.Prime 531455155350809 :=
  certify 531455155350809 3 (cons p2 (cons p2 (cons p2 (cons p13 (cons p19 (cons p53 (cons p5074623361 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1459 : Nat.Prime 1459 :=
  certify 1459 3 (cons p2 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 (cons p3 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4909 : Nat.Prime 4909 :=
  certify 4909 6 (cons p2 (cons p2 (cons p3 (cons p409 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p5503 : Nat.Prime 5503 :=
  certify 5503 3 (cons p2 (cons p3 (cons p7 (cons p131 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p4463 : Nat.Prime 4463 :=
  certify 4463 5 (cons p2 (cons p23 (cons p97 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1794127 : Nat.Prime 1794127 :=
  certify 1794127 5 (cons p2 (cons p3 (cons p67 (cons p4463 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p28706033 : Nat.Prime 28706033 :=
  certify 28706033 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p1794127 nil))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p19319 : Nat.Prime 19319 :=
  certify 19319 11 (cons p2 (cons p13 (cons p743 nil))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38639 : Nat.Prime 38639 :=
  certify 38639 29 (cons p2 (cons p19319 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p77279 : Nat.Prime 77279 :=
  certify 77279 11 (cons p2 (cons p38639 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p16673 : Nat.Prime 16673 :=
  certify 16673 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p521 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p33347 : Nat.Prime 33347 :=
  certify 33347 2 (cons p2 (cons p16673 nil)) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p14205823 : Nat.Prime 14205823 :=
  certify 14205823 3 (cons p2 (cons p3 (cons p71 (cons p33347 nil)))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p20547011704566598999373 : Nat.Prime 20547011704566598999373 :=
  certify 20547011704566598999373 2 (cons p2 (cons p2 (cons p163 (cons p28706033 (cons p77279 (cons p14205823 nil)))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p316385133864526853932609995412471 : Nat.Prime 316385133864526853932609995412471 :=
  certify 316385133864526853932609995412471 15 (cons p2 (cons p3 (cons p5 (cons p19 (cons p4909 (cons p5503 (cons p20547011704566598999373 nil))))))) (by decide +kernel)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p1824266557538578174916103390028454586929 : Nat.Prime 1824266557538578174916103390028454586929 :=
  certify 1824266557538578174916103390028454586929 3 (cons p2 (cons p2 (cons p2 (cons p2 (cons p13 (cons p19 (cons p1459 (cons p316385133864526853932609995412471 nil)))))))) (by decide +kernel)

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

def forbidden : List ℕ := [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239]

def sieve : List ℕ := (List.range 248).filter fun d =>
  decide (151 ≤ d) && (d % 2 == 1) && !(d % 9 == 0) &&
    forbidden.all (fun r => !(d % r == 0))

theorem survives {d : ℕ} (lo : 151 ≤ d) (hi : d ≤ 247) (odd : d % 2 = 1)
    (nine : ¬ 9 ∣ d) (good : ∀ r : ℕ, r.Prime → r ∣ d → r = 3 ∨ r % 3 = 1) : d ∈ sieve := by
  have hf : factors forbidden := by
    unfold forbidden
    exact (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) (cons (by norm_num) nil))))))))))))))))))))))))))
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
theorem c151 : covered 151 :=
  cover 151 [23893494451050561064378, 3533366077686276449381827739137605, 19302803092667513132063491208261916]
    (cons p2854495385411919762116496381035264358442074113 (cons p5 (cons p4373689270176379261201 (cons p130530323901899210670077 nil)))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c157 : covered 157 :=
  cover 157 [4071641887260, 2479925239079744, 3618521461467173150, 22578400080665034474911402480, 32944712997798327741623986224411, 20065719805347486259845017165387949]
    (cons p5 (cons p2790467761 (cons p5941035366826969 (cons p2203942033439148343973 (cons p182687704666362864775461208552445184771578920961 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c163 : covered 163 :=
  cover 163 [2527, 71400, 276334, 1775324, 6870887, 194117492, 79653221112742, 308275053524785, 8709439465450993, 216554878452865034, 87377826440216724154394093, 338170933283551872365092232, 9554062966601209624522787580, 237555924542637370755132996305, 10658384884829129261396542533367630536]
    (cons p5 (cons p653 (cons p9781 (cons p7807049 (cons p4826612561 (cons p9716134201585679932947173 (cons p11692013098647223345629483497433542615764159168513 nil))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c169 : covered 169 :=
  cover 169 [326, 503, 1044, 168201, 349280, 539134, 14059472, 29195339, 45064689, 310971980, 645752012, 996755446, 15062567284, 333158757355, 27847783501150, 253386384098600, 526172058879991, 812176897088936, 5818766511307527, 12083018455345401, 18650835351120444, 271464627260358708, 6233915400491639260, 22690948388011689034, 501885769246078827813, 521075080887502037082, 11525307948095976593839, 9391058638307280429614802605]
    (cons p53 (cons p157 (cons p677 (cons p615946323850313 (cons p215656329382891550920192462661 (cons p5 (cons p1613 (cons p180201997 (cons p1259036730797 (cons p408946876729703992293841657 nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c181 : covered 181 :=
  cover 181 [520122243, 1297778180, 6004736233, 945721496300, 71709688557260, 331796120098502, 827878005559936, 52256537332524283, 130387413485953523, 603294182065423211, 31683798272936789307678, 1750711592962066872460373070, 4368271761170108485855798145, 20211712685584561319625646773, 3183262414867735286665003158303]
    (cons p5 (cons p9413 (cons p178925762979037 (cons p3830538323149121 (cons p95016376135553173181 (cons p28739737348957 (cons p106646454159157789533685339377679881781493 nil))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c183 : covered 183 :=
  cover 183 [1119, 50336, 61022, 76860, 93176, 4190532, 16427021, 22112249, 25082907, 33763851, 55547905, 84817746, 97001693, 148114768, 1128082259, 1367546697, 1518500250, 1840840936, 3744199905, 3814605432, 4624353425, 5717130057, 6661334682, 8075374086, 257123021868, 311703988250, 495550355140, 1244865831356, 1675701448434, 2173873047659, 2926228773348, 7350942597233, 17424261957164, 26605623173984, 83910032114399, 112950455230176, 283741421822752, 495489404454618, 1196565087827692, 1450566765150554, 390489401598705894, 525633879069435644, 1320438274475628231, 2305843010287435776, 89003983582356372803]
    (cons p13 (cons p3456749 (cons p5080081 (cons p667055378149 (cons p4209508589941 (cons p19125556519918081 (cons p5 (cons p733 (cons p1709 (cons p12836737570021 (cons p368140581013 (cons p414194958733796530899181 nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c193 : covered 193 :=
  cover 193 [1545, 10731, 21453, 105511940975, 210921484589, 700766931342, 1400853781514, 1464875202865, 9729098822594, 17111565530977587, 34206524608379610, 237568447673794161, 4445398810068761811, 8886483443925497133, 61717701556125999406, 95652366231822281452, 2335672046957270450661447, 15512573438047441934044373, 606782221033959156789254281, 4029998037161518777922257836, 98405864230040631505409512935242]
    (cons p773 (cons p635283689603233836449 (cons p25564774360363212740382247547878573 (cons p5 (cons p3089 (cons p148997 (cons p14402030644704405877 (cons p378791300027089635677652285973 nil)))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c199 : covered 199 :=
  cover 199 [247010232, 1293430038975269328875771, 400866317400076689898262082511, 896364335596578238699711011638, 277805725421409603360896329934067965, 1454685768540431101576902987308296572910762569915035]
    (cons p797 (cons p1008116715344410461444141839610180239223178503751442552629 (cons p5 (cons p76554648784441 (cons p2099073106303095025303885460879717918033130293 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c201 : covered 201 :=
  cover 201 [930, 1676, 5798, 5973, 7204, 20658, 24914, 37238, 44911, 63843, 107393, 159994, 220783, 240194, 371388, 397980, 669458, 829691, 830638, 1417793, 1497294, 1709921, 2384924, 2869236, 2876323, 4396261, 5172032, 5334066, 6433118, 6863723, 15203126, 18425207, 22221609, 23736087, 25488509, 27404876, 42786236, 51184624, 57007004, 95893620, 97629036, 117744909, 152424663, 177006376, 183830844, 196916551, 319068446, 331240714, 740845251, 1043395215, 1136671616, 1370875934, 1629015006, 1755134209, 2740227215, 3925492210, 6128728236, 12148002000, 13559638700, 20434609597, 21170170800, 45703570911, 112173683324, 157871644010, 836509254841, 1306011479551, 64997064227134120, 224772476934339565, 405170741455050001, 1443408419751076650, 1740814003297099313, 15426204123528611123, 25948996289115289764, 58036919488730683823, 200474136051683155291, 1062245669350438670825, 1658445534518697140209, 12367473342729651706751]
    (cons p13 (cons p3217 (cons p192961 (cons p15152453 (cons p214473433 (cons p71848008781 (cons p175132692529 (cons p9739278030221 (cons p5 (cons p269 (cons p10453 (cons p132661 (cons p42875177 (cons p2559066073 (cons p15704900959651293774270521395753 nil))))))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c211 : covered 211 :=
  cover 211 [41895893657, 130232960764593059618159644876, 25655444313604908153488773280727, 57367317478181007276781504744917, 11301163778674576635801946543444946, 35129553053551233213797492154034831624056130509101640]
    (cons p5 (cons p95110361 (cons p6920400848110359047653995057624941367485834954585997077 (cons p18455044087121 (cons p178325724886188112393573476458482965256782477560753 nil))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c217 : covered 217 :=
  cover 217 [794, 990, 1879, 2364, 6593, 6960, 13206, 16470, 16617, 20724, 39320, 46340, 57794, 109652, 137976, 9368588609886, 65840172235023, 82114494775948, 125478750000624, 155794818306564, 196036358384665, 546685105650817, 881834271510067, 1099805380561362, 2086647185794119, 2625624651596353, 7322059549998367, 10403175115386052553933371, 9903671431163397939388201983, 69600604737707138463091338615, 86804428058544879987433267848, 164692970887611333413522780601, 207232888842483015682028948483, 577908785210523699259059383337, 821092242177468193110880625235536611907, 10997347890259114796795833162912316634631]
    (cons p113 (cons p5581 (cons p384773 (cons p867988564747274927163124868127898657976489313137639569 (cons p5 (cons p29 (cons p8681 (cons p31249 (cons p49477 (cons p776729668507005203702993 (cons p139335546032913681584758997 nil))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c219 : covered 219 :=
  cover 219 [506, 1705, 2950, 17232, 29813, 100316, 10430789, 14369421, 18046091, 24860237, 60720609, 83648513, 436171298, 613482692, 754610894, 845131750, 2539077923, 25653239800, 511550883742, 1663522395076, 2878025505591, 6459505596274, 9683839817730, 11175456317634, 15527682489245, 21390884628956, 37602630226792, 97839401760361, 379913228146282, 59221337238391132, 73581468253338528, 81583120553655494, 127301768223083912, 229958166143367870, 316789617823928637, 428338779344139936, 2476384720851958943, 4327664512279800219, 9615873528492500184, 2619497614714296652888, 3608611349503786603249, 36674171401108638150864, 109536261284917670817894, 417762526628141697738742193, 1622183979401091128933318666]
    (cons p5 (cons p293 (cons p877 (cons p9929 (cons p1013533 (cons p704710824913 (cons p649301712182209 (cons p142406868765525436670617 (cons p13 (cons p371335727233 (cons p9444732965601851473921 (cons p18478609113710122023550126425157 nil)))))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c223 : covered 223 :=
  cover 223 [275194, 1053864, 25008027, 24560834768, 283122915641, 582824713303, 2231937689798, 6718461880162, 25728470233897, 599614999594511181, 244393503358089368374, 5799419069808860140063, 22208979312964520489300, 177147602543355220096858, 4203684509794681679062447, 16098085203443742921168357, 517591485256396069487301816, 5966491440421013605349872569, 375174010152303966679270869493, 4324786214621150286728493258261, 3733182995348535372655074360049364299575]
    (cons p95768689 (cons p52016435676012089 (cons p2705981985587527191852752325795076108854553 (cons p5 (cons p11597 (cons p6530333 (cons p6912010464887165201 (cons p5150313398606574060240971858429891941 nil)))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c229 : covered 229 :=
  cover 229 [123223, 1287105, 9535254, 15281495, 57694328, 130672445, 427416560, 684991084, 4464487419, 5857375678, 7154926505, 53005800802, 61181953212, 453253911444, 726398827083, 11021161311378, 494022149865859, 1641006423032070, 5160201721185070, 38228292676890109, 61265851790222729, 73557903577096942, 523885811393880196, 768333202769078205, 5692038438777004062, 7694279085052653951, 9122237980174736592, 78004482208710327878, 344895078465220532211, 3602527089135045858590, 26688580675922040468825, 42771950136577697112444, 365744001714435802555974, 6579045653417292374800881, 30847541277238468720182570849, 4593074354009722492059769535851]
    (cons p5 (cons p2749 (cons p5523481 (cons p84948746297 (cons p6211454306149 (cons p21535805979875847804128272826013997 (cons p602633653 (cons p33074236421 (cons p44185520789894155033573 (cons p979593335915791354913977669 nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c237 : covered 237 :=
  cover 237 [6934, 77383686556, 347696105761, 1692720976731, 7605640386747, 13842497694006, 302796199814853, 686764484503204, 15022554503687385, 84876992003745067479, 3379127768811130536134, 15182910227816893488260, 27633360128788663940780, 167647847340647661982405, 604462909806764831539200, 753266046804539615245781, 29989071902400752807070848, 6745650721486440328284747236939, 30309185192062313287455221977812, 1206671053187391668292569820503929, 59866278624413058035069168919307538]
    (cons p5 (cons p317 (cons p151681 (cons p381364611866507317969 (cons p2408840984250243046611173150925486103064449 (cons p13 (cons p18890331057055511701 (cons p604462909806215075725313 (cons p1487840558911519281039078769 nil))))))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c241 : covered 241 :=
  cover 241 [6416853, 14176915405, 34453603877, 24400280512296684656836528, 59299048857280000051187685, 131010871732539457191098223282, 3054563042171384502289170186082755114585, 7423385275594669125076285823862690593571, 16400670751108655960001604125485014641204546, 28227647233153237722667242253320774306479771456829769316713]
    (cons p3533694129556768659166595001485837028996511802181406170435598282024550401 (cons p5 (cons p2640397 (cons p15594629 (cons p76119208744309 (cons p225486428396474227112409054380791819318562873 nil)))))) (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem c247 : covered 247 :=
  cover 247 [189, 267, 323, 503, 607, 858, 4054, 4897, 6918, 8998, 9081, 10867, 10967, 12997, 15352, 15494, 20354, 24582, 28842, 29108, 34727, 65242, 232406, 234553, 520502, 525713, 1166620, 1177401, 288857160, 348859901, 492823503, 925871030, 7460480344, 16555696525, 16708689416, 37449740329, 535172728690052716013, 646341273381434617830, 913066162331695558895, 1715383909598585046766, 13822214450096545715971, 30673143979469624825143, 30956597651232008684555, 69384050096184737896282, 984639968078663059717995335, 3968654669368318303397358254690, 4793041900489450302857728211249, 6770980833514298157686774743879, 12720689970976546265378418126546, 102500731030627163032211583878691, 227461358833233592212008628133177, 229563352596523587124265755102314, 514527963836859519198625392212250, 7301747263032184075020927763983967059, 13528125787480011953626172076629924461219769798545]
    (cons p53 (cons p157 (cons p515737 (cons p525313 (cons p100319871877063413185018007465640733935158188658416446422313 (cons p5 (cons p229 (cons p457 (cons p1613 (cons p104729 (cons p2638949 (cons p531455155350809 (cons p1824266557538578174916103390028454586929 nil))))))))))))) (by decide +kernel)

theorem checked : ∀ d ∈ sieve, covered d := by
  have enumeration : sieve = [151, 157, 163, 169, 181, 183, 193, 199, 201, 211, 217, 219, 223, 229, 237, 241, 247] := by decide +kernel
  rw [enumeration]
  intro d h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c151
  · exact c157
  · exact c163
  · exact c169
  · exact c181
  · exact c183
  · exact c193
  · exact c199
  · exact c201
  · exact c211
  · exact c217
  · exact c219
  · exact c223
  · exact c229
  · exact c237
  · exact c241
  · exact c247

end Aurifeuillean247

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro m p q n _ odd nine good lo hi hp hq hlt _ hd _ h
  have lower := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hd
  have hp' : 100 < p := by omega
  apply Aurifeuillean247.checked m
    (Aurifeuillean247.survives (by omega) hi odd nine good) p q n hp hq hp' hlt
  · apply dvd_trans (dvd_mul_right p q)
    exact h.elim (fun h' => dvd_mul_of_dvd_left h' _) (fun h' => dvd_mul_of_dvd_right h' _)
  · apply dvd_trans (dvd_mul_left q p)
    exact h.elim (fun h' => dvd_mul_of_dvd_left h' _) (fun h' => dvd_mul_of_dvd_right h' _)

