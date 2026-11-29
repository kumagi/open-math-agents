import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Finite exclusions for primes of the form `2 * 5^w - 1` dividing `1 + 5^e`.
A proper divisor, a Fermat witness, or a failed necessary order test
certifies each even width through 1200. The remaining question is a
uniform upper bound for widths exceeding 1200.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R2

private theorem shift_eq_neg {r e : ℕ} (h : r ∣ 1+(5:ℕ)^e) : (5:ZMod r)^e = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at z
  exact eq_neg_of_add_eq_zero_right z

/-- After removing the power of two from r-1, the fourth power of the
corresponding power of five is -1. -/
theorem odd_part_test {r e k m : ℕ} (hr : r.Prime) (hr2 : r≠2)
    (he : e%8=4) (hdiv : r∣1+(5:ℕ)^e) (factor : r-1=2^k*m) (hm : Odd m) :
    (5:ZMod r)^(4*m) = -1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact (2<r) := ⟨lt_of_le_of_ne hr.two_le hr2.symm⟩
  let t := e/4
  have ht : e=4*t := by dsimp [t]; omega
  have hto : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have neg := shift_eq_neg hdiv
  have nz : (5:ZMod r) ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by omega : e≠0)] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  let z := (5:ZMod r)^(4*m)
  have hzt : z^t = -1 := by
    dsimp [z]
    rw [←pow_mul,show 4*m*t=e*m by rw [ht]; ring,pow_mul,neg,hm.neg_one_pow]
  have pow2 : z^(2^k)=1 := by
    dsimp [z]
    rw [←pow_mul,show 4*m*2^k=(r-1)*4 by rw [factor]; ring,pow_mul,
      ZMod.pow_card_sub_one_eq_one nz,one_pow]
  have hdouble : z^(2*t)=1 := by rw [pow_mul',hzt]; norm_num
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one pow2)
  have dvdT := orderOf_dvd_of_pow_eq_one hdouble
  have hj1 : j≤1 := by
    by_contra! h
    have even : 4∣2*t := (pow_dvd_pow 2 (by omega : 2≤j)).trans (hj ▸ dvdT)
    have odd := Nat.odd_iff.mp hto
    omega
  have zsquare : z^2=1 := orderOf_dvd_iff_pow_eq_one.mp
    (hj.symm ▸ pow_dvd_pow 2 hj1)
  have zne : z≠1 := fun one => ZMod.neg_one_ne_one (by simpa [one] using hzt.symm)
  exact (sq_eq_one_iff.mp zsquare).resolve_left zne

/-- Removing a prime power from r-1 is valid whenever that prime cannot
divide the exponent. -/
theorem removed_prime_test {r e q j m : ℕ} (hr : r.Prime) (hq : q.Prime) (hq2 : q≠2)
    (he : 0<e) (hdiv : r∣1+(5:ℕ)^e) (hnot : ¬q∣e)
    (factor : r-1=q^j*m) : (5:ZMod r)^m=1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have neg := shift_eq_neg hdiv
  have nz : (5:ZMod r) ≠ 0 := by
    intro zero
    rw [zero,zero_pow he.ne'] at neg
    exact neg_ne_zero.mpr one_ne_zero neg.symm
  let o := orderOf (5:ZMod r)
  have per : o∣r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have there : o∣2*e := orderOf_dvd_of_pow_eq_one (by rw [pow_mul',neg]; norm_num)
  have qNot : ¬q∣o := by
    intro hd
    exact (hq.dvd_mul.mp (hd.trans there)).elim
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)) hnot
  have cop : Nat.Coprime o (q^j) := ((hq.coprime_iff_not_dvd.mpr qNot).symm).pow_right _
  exact orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left (factor ▸ per))

/-- The exclusions for the exponent also forbid its small odd prime factors. -/
theorem small_prime_not_dvd {e q : ℕ} (he : e % 8 = 4)
    (avoid : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → e % (2*d) ≠ d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq70 : q ≤ 70) : ¬ q ∣ e := by
  intro hqe
  let t := e/4
  have ht : e=4*t := by dsimp [t]; omega
  have hto : t % 2 = 1 := by dsimp [t]; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq4 : ¬ q ∣ 4 := by
    intro h
    have a : q ∣ 2*2 := by norm_num; exact h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((hq.dvd_mul.mp a).elim id id))
  have hqt := (hq.dvd_mul.mp (ht ▸ hqe)).resolve_left hq4
  have hmod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_odd hqt hto
  have hs : e % (2*(4*q))=4*q := by
    rw [ht,show 2*(4*q)=4*(2*q) by ring,Nat.mul_mod_mul_left,hmod]
  exact avoid (4*q) (by omega) (by omega) (by omega) hs

private theorem smoothShape {w : ℕ} (hp : (2*5^w-1).Prime) :
    Even w ∧ 2 ≤ w ∧ 5 < 2*5^w-1 := by
  have one : 1 ≤ (5:ℕ)^w := Nat.one_le_pow _ _ (by decide)
  have w0 : w ≠ 0 := by rintro rfl; norm_num at hp
  have h5 : 5 ≤ 5^w := by
    calc
      5 = 5^1 := by norm_num
      _ ≤ 5^w := Nat.pow_le_pow_right (by decide) (by omega)
  have big : 5 < 2*5^w-1 := by omega
  have ev : Even w := by
    by_contra h
    have neg := (Nat.not_even_iff_odd.mp h).neg_one_pow (α := ZMod 3)
    have z : (((2*5^w-1 : ℕ) : ZMod 3)) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
        show ((5:ℕ):ZMod 3)=(-1:ZMod 3) by decide, neg]
      decide
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp z
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  exact ⟨ev,by rw [Nat.even_iff] at ev; omega,big⟩

private def modSquare (m x : ℕ) : ℕ := x*x % m

private theorem modSquare_pow {m a b : ℕ} (h : a = b % m) :
    modSquare m a = b^2 % m := by
  rw [modSquare, h, ← Nat.mul_mod, pow_two]

private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e =>
    let x := modPower m f a (e/16)
    modSquare m (modSquare m (modSquare m (modSquare m x))) * a^(e%16) % m

private theorem modPower_eq (m : ℕ) : ∀ f a e : ℕ, e<16^f → modPower m f a e = a^e%m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f+1, a, e, h => by
    have hlt : e/16<16^f := by rw [pow_succ] at h; omega
    unfold modPower
    dsimp only
    let b := a^(e/16)
    have h16 : modSquare m (modSquare m (modSquare m (modSquare m
        (modPower m f a (e/16))))) = b^16%m := by
      rw [show (b^16 : ℕ) = (((b^2)^2)^2)^2 by ring]
      exact modSquare_pow (modSquare_pow (modSquare_pow (modSquare_pow (modPower_eq m f a (e/16) hlt))))
    rw [h16, Nat.mod_mul_mod]
    dsimp [b]
    rw [← pow_mul, ← pow_add, Nat.mul_comm (e/16) 16, Nat.div_add_mod]

private def candidate (w : ℕ) : ℕ := 2*5^w-1

private theorem divisor_check {w d : ℕ} (dlo : 1 < d) (dhi : d < candidate w)
    (h : candidate w % d = 0) : ¬ (candidate w).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with hd | hd <;> omega

private theorem power_nonzero {w : ℕ} (large : 5 < candidate w) :
    (5:ZMod (candidate w)) ≠ 0 := by
  intro zero
  exact (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_eq_zero_iff 5 _).mp zero)

private theorem power_eq_one {r e f : ℕ} (rlo : 1 < r) (depth : e < 16^f)
    (h : (5:ZMod r)^e = 1) : modPower r f 5 e = 1 := by
  have c : (((5^e:ℕ) : ZMod r)) = ((1:ℕ) : ZMod r) := by simpa using h
  rw [modPower_eq _ _ _ _ depth]
  simpa only [Nat.mod_eq_of_lt rlo] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp c

private theorem power_eq_neg {r e f : ℕ} (rlo : 1 < r) (depth : e < 16^f)
    (h : (5:ZMod r)^e = -1) : modPower r f 5 e = r-1 := by
  have c : (((5^e:ℕ) : ZMod r)) = ((r-1:ℕ) : ZMod r) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub, Nat.cast_pow]
    exact h
  rw [modPower_eq _ _ _ _ depth]
  simpa only [Nat.mod_eq_of_lt (by omega : r-1<r)] using (ZMod.natCast_eq_natCast_iff' _ _ _).mp c

private theorem fermat_check {w f : ℕ} (depth : candidate w-1<16^f)
    (fail : modPower (candidate w) f 5 (candidate w-1) ≠ 1) : ¬ (candidate w).Prime := by
  intro hp
  let _ : Fact (candidate w).Prime := ⟨hp⟩
  have large : 5 < candidate w := (smoothShape hp).2.2
  exact fail (power_eq_one (by omega) depth (ZMod.pow_card_sub_one_eq_one (power_nonzero large)))

private theorem odd_check {w f k e : ℕ} (he : e%8=4)
    (hp : (candidate w).Prime) (hd : candidate w ∣ 1+5^e)
    (letRemainder : let r := candidate w; let m := (r-1)/2^k;
      r-1=2^k*m ∧ m%2=1 ∧ 4*m<16^f ∧ modPower r f 5 (4*m) ≠ r-1) : False := by
  rcases letRemainder with ⟨fac, hm, depth, fail⟩
  have large : 5 < candidate w := (smoothShape hp).2.2
  exact fail (power_eq_neg (by omega) depth
    (odd_part_test hp (by omega) he hd fac (Nat.odd_iff.mpr hm)))

private theorem small_check {w f q j e : ℕ} (he : e%8=4)
    (avoid : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → e%(2*d)≠d)
    (hp : (candidate w).Prime) (hd : candidate w ∣ 1+5^e)
    (hq : q.Prime ∧ q≠2 ∧ q≤70)
    (letRemainder : let r := candidate w; let m := (r-1)/q^j;
      r-1=q^j*m ∧ m<16^f ∧ modPower r f 5 m ≠ 1) : False := by
  rcases letRemainder with ⟨fac, depth, fail⟩
  have large : 5 < candidate w := (smoothShape hp).2.2
  exact fail (power_eq_one (by omega) depth
    (removed_prime_test hp hq.1 hq.2.1 (by omega) hd
      (small_prime_not_dvd he avoid hq.1 hq.2.1 hq.2.2) fac))

private def divisorRows : List (ℕ × ℕ) := [
  (2, 7), (8, 7), (10, 17), (12, 113), (14, 7), (18, 127),
  (20, 7), (22, 457), (26, 7), (28, 47), (32, 7), (38, 7),
  (40, 89), (42, 17), (44, 7), (46, 977), (50, 7), (52, 2647),
  (56, 7), (58, 17), (60, 127), (62, 7), (64, 23), (68, 7),
  (72, 263), (74, 7), (80, 7), (84, 89), (86, 7), (88, 79),
  (90, 17), (92, 7), (98, 7), (100, 5711), (102, 127), (104, 7),
  (106, 17), (108, 23), (110, 7), (116, 7), (118, 463), (120, 47),
  (122, 7), (124, 113), (126, 167), (128, 7), (130, 23), (134, 7),
  (136, 73), (138, 17), (140, 7), (144, 127), (146, 7), (152, 7),
  (154, 17), (158, 7), (160, 103), (164, 7), (166, 47), (170, 7),
  (172, 89), (174, 23), (176, 7), (182, 7), (186, 17), (188, 7),
  (192, 881), (194, 7), (196, 23), (200, 7), (202, 17), (204, 617),
  (206, 7), (208, 73), (210, 223), (212, 7), (216, 89), (218, 7),
  (222, 239), (224, 7), (226, 8999), (228, 127), (230, 7), (234, 17),
  (236, 7), (238, 607), (240, 23), (242, 7), (244, 79), (246, 9463),
  (248, 7), (250, 17), (252, 1327), (254, 7), (256, 5119), (258, 47),
  (260, 7), (262, 23), (266, 7), (270, 127), (272, 7), (278, 7),
  (280, 73), (282, 17), (284, 7), (286, 4289), (290, 7), (292, 167),
  (296, 7), (298, 17), (300, 503), (302, 7), (304, 47), (306, 23),
  (308, 7), (312, 127), (314, 7), (320, 7), (322, 79), (324, 2089),
  (326, 7), (328, 23), (330, 17), (332, 7), (334, 263), (338, 7),
  (342, 439), (344, 7), (346, 17), (348, 89), (350, 7), (352, 73),
  (354, 127), (356, 7), (362, 7), (364, 103), (368, 7), (372, 23),
  (374, 7), (378, 17), (380, 7), (386, 7), (388, 5689), (392, 7),
  (394, 17), (396, 47), (398, 7), (400, 79), (404, 7), (410, 7),
  (414, 7583), (416, 7), (422, 7), (424, 73), (426, 17), (428, 7),
  (430, 4463), (432, 223), (434, 7), (436, 89), (438, 23), (440, 7),
  (442, 17), (446, 7), (450, 9511), (452, 7), (456, 1913), (458, 7),
  (460, 23), (464, 7), (466, 103), (468, 4457), (470, 7), (472, 233),
  (474, 17), (476, 7), (478, 79), (480, 89), (482, 7), (486, 479),
  (488, 7), (490, 17), (494, 7), (496, 73), (500, 7), (504, 23),
  (506, 7), (510, 1399), (512, 7), (518, 7), (522, 17), (524, 7),
  (526, 23), (528, 3823), (530, 7), (534, 47), (536, 7), (538, 17),
  (540, 431), (542, 7), (546, 2383), (548, 7), (550, 1049), (554, 7),
  (556, 79), (560, 7), (562, 137), (564, 127), (566, 7), (568, 73),
  (570, 17), (572, 7), (578, 7), (580, 47), (584, 7), (586, 17),
  (590, 7), (592, 23), (596, 7), (600, 1777), (602, 7), (604, 4391),
  (606, 127), (608, 7), (610, 3761), (612, 89), (614, 7), (618, 17),
  (620, 7), (624, 167), (626, 7), (628, 1249), (630, 383), (632, 7),
  (634, 17), (636, 23), (638, 7), (640, 73), (644, 7), (646, 1423),
  (648, 127), (650, 7), (654, 223), (656, 7), (658, 23), (662, 7),
  (666, 17), (668, 7), (670, 103), (672, 47), (674, 7), (680, 7),
  (682, 17), (684, 113), (686, 7), (688, 257), (690, 127), (692, 7),
  (698, 7), (700, 89), (702, 23), (704, 7), (710, 7), (712, 73),
  (714, 17), (716, 7), (718, 47), (720, 2113), (722, 7), (724, 23),
  (726, 281), (728, 7), (730, 17), (732, 127), (734, 7), (738, 1831),
  (740, 7), (744, 89), (746, 7), (748, 311), (750, 1999), (752, 7),
  (754, 1201), (758, 7), (760, 3583), (762, 17), (764, 7), (768, 23),
  (770, 7), (772, 103), (774, 127), (776, 7), (778, 17), (780, 439),
  (782, 7), (784, 73), (786, 433), (788, 7), (790, 23), (794, 7),
  (796, 113), (800, 7), (802, 503), (806, 7), (810, 17), (812, 7),
  (816, 127), (818, 7), (820, 617), (824, 7), (826, 17), (828, 593),
  (830, 7), (832, 89), (834, 23), (836, 7), (840, 2833), (842, 7),
  (844, 607), (846, 3767), (848, 7), (854, 7), (856, 23), (858, 17),
  (860, 7), (862, 359), (864, 4513), (866, 7), (868, 79), (872, 7),
  (874, 17), (876, 89), (878, 7), (884, 7), (890, 7), (896, 7),
  (898, 857), (900, 23), (902, 7), (906, 17), (908, 7), (912, 919),
  (914, 7), (920, 7), (922, 17), (924, 2393), (926, 7), (928, 73),
  (932, 7), (934, 457), (936, 233), (938, 7), (942, 127), (944, 7),
  (946, 79), (948, 47), (950, 7), (954, 17), (956, 7), (960, 3343),
  (962, 7), (964, 89), (966, 23), (968, 7), (970, 17), (974, 7),
  (976, 103), (980, 7), (984, 127), (986, 7), (988, 23), (992, 7),
  (994, 47), (998, 7), (1000, 73), (1002, 17), (1004, 7), (1006, 281),
  (1008, 89), (1010, 7), (1012, 383), (1014, 2423), (1016, 7), (1018, 17),
  (1020, 113), (1022, 7), (1024, 79), (1026, 127), (1028, 7), (1032, 23),
  (1034, 7), (1038, 5953), (1040, 7), (1042, 463), (1044, 5081), (1046, 7),
  (1050, 17), (1052, 7), (1054, 23), (1058, 7), (1062, 3271), (1064, 7),
  (1066, 17), (1068, 127), (1070, 7), (1072, 73), (1074, 1049), (1076, 7),
  (1078, 103), (1082, 7), (1086, 47), (1088, 7), (1094, 7), (1096, 89),
  (1098, 17), (1100, 7), (1102, 79), (1106, 7), (1110, 127), (1112, 7),
  (1114, 17), (1118, 7), (1120, 23), (1122, 167), (1124, 7), (1130, 7),
  (1132, 47), (1134, 647), (1136, 7), (1140, 89), (1142, 7), (1144, 73),
  (1146, 17), (1148, 7), (1152, 127), (1154, 7), (1160, 7), (1162, 17),
  (1164, 23), (1166, 7), (1168, 233), (1172, 7), (1174, 239), (1178, 7),
  (1180, 79), (1184, 7), (1186, 23), (1188, 8543), (1190, 7), (1194, 17),
  (1196, 7), (1200, 257)
]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem divisor_checks : divisorRows.all (fun (w,d) =>
    decide (1 < d ∧ d < candidate w ∧ candidate w % d = 0)) = true := by
  decide +kernel

private theorem divisor_row {w : ℕ} (h : w ∈ divisorRows.map Prod.fst) : ¬ (candidate w).Prime := by
  obtain ⟨⟨x,d⟩, hm, e⟩ := List.mem_map.mp h
  change x = w at e
  subst x
  have checked := of_decide_eq_true (List.all_eq_true.mp divisor_checks (w,d) hm)
  exact divisor_check checked.1 checked.2.1 checked.2.2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_34 : ¬ (candidate 34).Prime :=
  fermat_check (f:=20) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_36 : ¬ (candidate 36).Prime :=
  fermat_check (f:=22) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_48 : ¬ (candidate 48).Prime :=
  fermat_check (f:=29) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_66 : ¬ (candidate 66).Prime :=
  fermat_check (f:=39) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_70 : ¬ (candidate 70).Prime :=
  fermat_check (f:=41) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_76 : ¬ (candidate 76).Prime :=
  fermat_check (f:=45) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_78 : ¬ (candidate 78).Prime :=
  fermat_check (f:=46) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_82 : ¬ (candidate 82).Prime :=
  fermat_check (f:=48) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_94 : ¬ (candidate 94).Prime :=
  fermat_check (f:=55) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_112 : ¬ (candidate 112).Prime :=
  fermat_check (f:=66) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_114 : ¬ (candidate 114).Prime :=
  fermat_check (f:=67) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_132 : ¬ (candidate 132).Prime :=
  fermat_check (f:=77) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_142 : ¬ (candidate 142).Prime :=
  fermat_check (f:=83) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_148 : ¬ (candidate 148).Prime :=
  fermat_check (f:=87) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_150 : ¬ (candidate 150).Prime :=
  fermat_check (f:=88) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_156 : ¬ (candidate 156).Prime :=
  fermat_check (f:=91) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_162 : ¬ (candidate 162).Prime :=
  fermat_check (f:=95) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_168 : ¬ (candidate 168).Prime :=
  fermat_check (f:=98) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_180 : ¬ (candidate 180).Prime :=
  fermat_check (f:=105) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_184 : ¬ (candidate 184).Prime :=
  fermat_check (f:=108) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_190 : ¬ (candidate 190).Prime :=
  fermat_check (f:=111) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_198 : ¬ (candidate 198).Prime :=
  fermat_check (f:=116) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_214 : ¬ (candidate 214).Prime :=
  fermat_check (f:=125) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_220 : ¬ (candidate 220).Prime :=
  fermat_check (f:=128) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_232 : ¬ (candidate 232).Prime :=
  fermat_check (f:=135) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_264 : ¬ (candidate 264).Prime :=
  fermat_check (f:=154) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_268 : ¬ (candidate 268).Prime :=
  fermat_check (f:=156) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_276 : ¬ (candidate 276).Prime :=
  fermat_check (f:=161) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_288 : ¬ (candidate 288).Prime :=
  fermat_check (f:=168) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_294 : ¬ (candidate 294).Prime :=
  fermat_check (f:=171) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_310 : ¬ (candidate 310).Prime :=
  fermat_check (f:=181) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_316 : ¬ (candidate 316).Prime :=
  fermat_check (f:=184) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_318 : ¬ (candidate 318).Prime :=
  fermat_check (f:=185) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_336 : ¬ (candidate 336).Prime :=
  fermat_check (f:=196) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_340 : ¬ (candidate 340).Prime :=
  fermat_check (f:=198) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_358 : ¬ (candidate 358).Prime :=
  fermat_check (f:=209) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_360 : ¬ (candidate 360).Prime :=
  fermat_check (f:=210) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_366 : ¬ (candidate 366).Prime :=
  fermat_check (f:=213) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_370 : ¬ (candidate 370).Prime :=
  fermat_check (f:=216) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_376 : ¬ (candidate 376).Prime :=
  fermat_check (f:=219) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_382 : ¬ (candidate 382).Prime :=
  fermat_check (f:=222) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_384 : ¬ (candidate 384).Prime :=
  fermat_check (f:=224) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_390 : ¬ (candidate 390).Prime :=
  fermat_check (f:=227) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_402 : ¬ (candidate 402).Prime :=
  fermat_check (f:=234) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_406 : ¬ (candidate 406).Prime :=
  fermat_check (f:=236) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_408 : ¬ (candidate 408).Prime :=
  fermat_check (f:=238) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_412 : ¬ (candidate 412).Prime :=
  fermat_check (f:=240) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_418 : ¬ (candidate 418).Prime :=
  fermat_check (f:=243) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_420 : ¬ (candidate 420).Prime :=
  fermat_check (f:=245) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_444 : ¬ (candidate 444).Prime :=
  fermat_check (f:=258) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_448 : ¬ (candidate 448).Prime :=
  fermat_check (f:=261) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_454 : ¬ (candidate 454).Prime :=
  fermat_check (f:=264) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_462 : ¬ (candidate 462).Prime :=
  fermat_check (f:=269) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_484 : ¬ (candidate 484).Prime :=
  fermat_check (f:=282) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_492 : ¬ (candidate 492).Prime :=
  fermat_check (f:=286) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_498 : ¬ (candidate 498).Prime :=
  fermat_check (f:=290) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_502 : ¬ (candidate 502).Prime :=
  fermat_check (f:=292) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_508 : ¬ (candidate 508).Prime :=
  fermat_check (f:=296) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_514 : ¬ (candidate 514).Prime :=
  fermat_check (f:=299) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_516 : ¬ (candidate 516).Prime :=
  fermat_check (f:=300) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_520 : ¬ (candidate 520).Prime :=
  fermat_check (f:=303) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_532 : ¬ (candidate 532).Prime :=
  fermat_check (f:=310) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_544 : ¬ (candidate 544).Prime :=
  fermat_check (f:=317) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_552 : ¬ (candidate 552).Prime :=
  fermat_check (f:=321) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_558 : ¬ (candidate 558).Prime :=
  fermat_check (f:=325) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_574 : ¬ (candidate 574).Prime :=
  fermat_check (f:=334) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_576 : ¬ (candidate 576).Prime :=
  fermat_check (f:=335) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_582 : ¬ (candidate 582).Prime :=
  fermat_check (f:=339) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_588 : ¬ (candidate 588).Prime :=
  fermat_check (f:=342) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_594 : ¬ (candidate 594).Prime :=
  fermat_check (f:=346) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_598 : ¬ (candidate 598).Prime :=
  fermat_check (f:=348) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_616 : ¬ (candidate 616).Prime :=
  fermat_check (f:=358) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_622 : ¬ (candidate 622).Prime :=
  fermat_check (f:=362) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_642 : ¬ (candidate 642).Prime :=
  fermat_check (f:=373) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_652 : ¬ (candidate 652).Prime :=
  fermat_check (f:=379) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_660 : ¬ (candidate 660).Prime :=
  fermat_check (f:=384) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_664 : ¬ (candidate 664).Prime :=
  fermat_check (f:=386) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_676 : ¬ (candidate 676).Prime :=
  fermat_check (f:=393) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_678 : ¬ (candidate 678).Prime :=
  fermat_check (f:=394) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_694 : ¬ (candidate 694).Prime :=
  fermat_check (f:=404) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_696 : ¬ (candidate 696).Prime :=
  fermat_check (f:=405) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_706 : ¬ (candidate 706).Prime :=
  fermat_check (f:=411) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_708 : ¬ (candidate 708).Prime :=
  fermat_check (f:=412) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_736 : ¬ (candidate 736).Prime :=
  fermat_check (f:=428) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_742 : ¬ (candidate 742).Prime :=
  fermat_check (f:=431) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_756 : ¬ (candidate 756).Prime :=
  fermat_check (f:=440) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_766 : ¬ (candidate 766).Prime :=
  fermat_check (f:=445) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_792 : ¬ (candidate 792).Prime :=
  fermat_check (f:=460) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_798 : ¬ (candidate 798).Prime :=
  fermat_check (f:=464) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_804 : ¬ (candidate 804).Prime :=
  fermat_check (f:=467) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_808 : ¬ (candidate 808).Prime :=
  fermat_check (f:=470) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_814 : ¬ (candidate 814).Prime :=
  fermat_check (f:=473) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_822 : ¬ (candidate 822).Prime :=
  fermat_check (f:=478) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_838 : ¬ (candidate 838).Prime :=
  fermat_check (f:=487) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_850 : ¬ (candidate 850).Prime :=
  fermat_check (f:=494) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_852 : ¬ (candidate 852).Prime :=
  fermat_check (f:=495) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_870 : ¬ (candidate 870).Prime :=
  fermat_check (f:=506) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_880 : ¬ (candidate 880).Prime :=
  fermat_check (f:=512) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_882 : ¬ (candidate 882).Prime :=
  fermat_check (f:=513) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_886 : ¬ (candidate 886).Prime :=
  fermat_check (f:=515) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_888 : ¬ (candidate 888).Prime :=
  fermat_check (f:=516) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_892 : ¬ (candidate 892).Prime :=
  fermat_check (f:=519) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_894 : ¬ (candidate 894).Prime :=
  fermat_check (f:=520) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_904 : ¬ (candidate 904).Prime :=
  fermat_check (f:=526) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_910 : ¬ (candidate 910).Prime :=
  fermat_check (f:=529) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_916 : ¬ (candidate 916).Prime :=
  fermat_check (f:=532) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_918 : ¬ (candidate 918).Prime :=
  fermat_check (f:=534) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_930 : ¬ (candidate 930).Prime :=
  fermat_check (f:=541) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_940 : ¬ (candidate 940).Prime :=
  fermat_check (f:=546) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_952 : ¬ (candidate 952).Prime :=
  fermat_check (f:=553) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_958 : ¬ (candidate 958).Prime :=
  fermat_check (f:=557) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_972 : ¬ (candidate 972).Prime :=
  fermat_check (f:=565) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_978 : ¬ (candidate 978).Prime :=
  fermat_check (f:=568) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_982 : ¬ (candidate 982).Prime :=
  fermat_check (f:=571) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_990 : ¬ (candidate 990).Prime :=
  fermat_check (f:=575) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_996 : ¬ (candidate 996).Prime :=
  fermat_check (f:=579) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1030 : ¬ (candidate 1030).Prime :=
  fermat_check (f:=599) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1036 : ¬ (candidate 1036).Prime :=
  fermat_check (f:=602) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1048 : ¬ (candidate 1048).Prime :=
  fermat_check (f:=609) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1056 : ¬ (candidate 1056).Prime :=
  fermat_check (f:=614) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1060 : ¬ (candidate 1060).Prime :=
  fermat_check (f:=616) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1080 : ¬ (candidate 1080).Prime :=
  fermat_check (f:=628) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1084 : ¬ (candidate 1084).Prime :=
  fermat_check (f:=630) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1090 : ¬ (candidate 1090).Prime :=
  fermat_check (f:=633) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1092 : ¬ (candidate 1092).Prime :=
  fermat_check (f:=635) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1104 : ¬ (candidate 1104).Prime :=
  fermat_check (f:=642) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1108 : ¬ (candidate 1108).Prime :=
  fermat_check (f:=644) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1116 : ¬ (candidate 1116).Prime :=
  fermat_check (f:=649) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1126 : ¬ (candidate 1126).Prime :=
  fermat_check (f:=654) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1128 : ¬ (candidate 1128).Prime :=
  fermat_check (f:=656) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1138 : ¬ (candidate 1138).Prime :=
  fermat_check (f:=661) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1150 : ¬ (candidate 1150).Prime :=
  fermat_check (f:=668) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1156 : ¬ (candidate 1156).Prime :=
  fermat_check (f:=672) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1158 : ¬ (candidate 1158).Prime :=
  fermat_check (f:=673) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1170 : ¬ (candidate 1170).Prime :=
  fermat_check (f:=680) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1176 : ¬ (candidate 1176).Prime :=
  fermat_check (f:=683) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1182 : ¬ (candidate 1182).Prime :=
  fermat_check (f:=687) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1192 : ¬ (candidate 1192).Prime :=
  fermat_check (f:=693) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem fermat_1198 : ¬ (candidate 1198).Prime :=
  fermat_check (f:=696) (by decide +kernel) (by decide +kernel)

private def fermatWidths0 : List ℕ := [
  34, 36, 48, 66, 70, 76, 78, 82, 94, 112,
  114, 132
]

private theorem fermat_chunk0 {w : ℕ} (h : w ∈ fermatWidths0) : ¬ (candidate w).Prime := by
  simp only [fermatWidths0,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_34
  · exact fermat_36
  · exact fermat_48
  · exact fermat_66
  · exact fermat_70
  · exact fermat_76
  · exact fermat_78
  · exact fermat_82
  · exact fermat_94
  · exact fermat_112
  · exact fermat_114
  · exact fermat_132

private def fermatWidths1 : List ℕ := [
  142, 148, 150, 156, 162, 168, 180, 184, 190, 198,
  214, 220
]

private theorem fermat_chunk1 {w : ℕ} (h : w ∈ fermatWidths1) : ¬ (candidate w).Prime := by
  simp only [fermatWidths1,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_142
  · exact fermat_148
  · exact fermat_150
  · exact fermat_156
  · exact fermat_162
  · exact fermat_168
  · exact fermat_180
  · exact fermat_184
  · exact fermat_190
  · exact fermat_198
  · exact fermat_214
  · exact fermat_220

private def fermatWidths2 : List ℕ := [
  232, 264, 268, 276, 288, 294, 310, 316, 318, 336,
  340, 358
]

private theorem fermat_chunk2 {w : ℕ} (h : w ∈ fermatWidths2) : ¬ (candidate w).Prime := by
  simp only [fermatWidths2,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_232
  · exact fermat_264
  · exact fermat_268
  · exact fermat_276
  · exact fermat_288
  · exact fermat_294
  · exact fermat_310
  · exact fermat_316
  · exact fermat_318
  · exact fermat_336
  · exact fermat_340
  · exact fermat_358

private def fermatWidths3 : List ℕ := [
  360, 366, 370, 376, 382, 384, 390, 402, 406, 408,
  412, 418
]

private theorem fermat_chunk3 {w : ℕ} (h : w ∈ fermatWidths3) : ¬ (candidate w).Prime := by
  simp only [fermatWidths3,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_360
  · exact fermat_366
  · exact fermat_370
  · exact fermat_376
  · exact fermat_382
  · exact fermat_384
  · exact fermat_390
  · exact fermat_402
  · exact fermat_406
  · exact fermat_408
  · exact fermat_412
  · exact fermat_418

private def fermatWidths4 : List ℕ := [
  420, 444, 448, 454, 462, 484, 492, 498, 502, 508,
  514, 516
]

private theorem fermat_chunk4 {w : ℕ} (h : w ∈ fermatWidths4) : ¬ (candidate w).Prime := by
  simp only [fermatWidths4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_420
  · exact fermat_444
  · exact fermat_448
  · exact fermat_454
  · exact fermat_462
  · exact fermat_484
  · exact fermat_492
  · exact fermat_498
  · exact fermat_502
  · exact fermat_508
  · exact fermat_514
  · exact fermat_516

private def fermatWidths5 : List ℕ := [
  520, 532, 544, 552, 558, 574, 576, 582, 588, 594,
  598, 616
]

private theorem fermat_chunk5 {w : ℕ} (h : w ∈ fermatWidths5) : ¬ (candidate w).Prime := by
  simp only [fermatWidths5,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_520
  · exact fermat_532
  · exact fermat_544
  · exact fermat_552
  · exact fermat_558
  · exact fermat_574
  · exact fermat_576
  · exact fermat_582
  · exact fermat_588
  · exact fermat_594
  · exact fermat_598
  · exact fermat_616

private def fermatWidths6 : List ℕ := [
  622, 642, 652, 660, 664, 676, 678, 694, 696, 706,
  708, 736
]

private theorem fermat_chunk6 {w : ℕ} (h : w ∈ fermatWidths6) : ¬ (candidate w).Prime := by
  simp only [fermatWidths6,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_622
  · exact fermat_642
  · exact fermat_652
  · exact fermat_660
  · exact fermat_664
  · exact fermat_676
  · exact fermat_678
  · exact fermat_694
  · exact fermat_696
  · exact fermat_706
  · exact fermat_708
  · exact fermat_736

private def fermatWidths7 : List ℕ := [
  742, 756, 766, 792, 798, 804, 808, 814, 822, 838,
  850, 852
]

private theorem fermat_chunk7 {w : ℕ} (h : w ∈ fermatWidths7) : ¬ (candidate w).Prime := by
  simp only [fermatWidths7,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_742
  · exact fermat_756
  · exact fermat_766
  · exact fermat_792
  · exact fermat_798
  · exact fermat_804
  · exact fermat_808
  · exact fermat_814
  · exact fermat_822
  · exact fermat_838
  · exact fermat_850
  · exact fermat_852

private def fermatWidths8 : List ℕ := [
  870, 880, 882, 886, 888, 892, 894, 904, 910, 916,
  918, 930
]

private theorem fermat_chunk8 {w : ℕ} (h : w ∈ fermatWidths8) : ¬ (candidate w).Prime := by
  simp only [fermatWidths8,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_870
  · exact fermat_880
  · exact fermat_882
  · exact fermat_886
  · exact fermat_888
  · exact fermat_892
  · exact fermat_894
  · exact fermat_904
  · exact fermat_910
  · exact fermat_916
  · exact fermat_918
  · exact fermat_930

private def fermatWidths9 : List ℕ := [
  940, 952, 958, 972, 978, 982, 990, 996, 1030, 1036,
  1048, 1056
]

private theorem fermat_chunk9 {w : ℕ} (h : w ∈ fermatWidths9) : ¬ (candidate w).Prime := by
  simp only [fermatWidths9,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_940
  · exact fermat_952
  · exact fermat_958
  · exact fermat_972
  · exact fermat_978
  · exact fermat_982
  · exact fermat_990
  · exact fermat_996
  · exact fermat_1030
  · exact fermat_1036
  · exact fermat_1048
  · exact fermat_1056

private def fermatWidths10 : List ℕ := [
  1060, 1080, 1084, 1090, 1092, 1104, 1108, 1116, 1126, 1128,
  1138, 1150
]

private theorem fermat_chunk10 {w : ℕ} (h : w ∈ fermatWidths10) : ¬ (candidate w).Prime := by
  simp only [fermatWidths10,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_1060
  · exact fermat_1080
  · exact fermat_1084
  · exact fermat_1090
  · exact fermat_1092
  · exact fermat_1104
  · exact fermat_1108
  · exact fermat_1116
  · exact fermat_1126
  · exact fermat_1128
  · exact fermat_1138
  · exact fermat_1150

private def fermatWidths11 : List ℕ := [
  1156, 1158, 1170, 1176, 1182, 1192, 1198
]

private theorem fermat_chunk11 {w : ℕ} (h : w ∈ fermatWidths11) : ¬ (candidate w).Prime := by
  simp only [fermatWidths11,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fermat_1156
  · exact fermat_1158
  · exact fermat_1170
  · exact fermat_1176
  · exact fermat_1182
  · exact fermat_1192
  · exact fermat_1198

private def fermatWidths : List ℕ := fermatWidths0 ++ (fermatWidths1 ++ (fermatWidths2 ++ (fermatWidths3 ++ (fermatWidths4 ++ (fermatWidths5 ++ (fermatWidths6 ++ (fermatWidths7 ++ (fermatWidths8 ++ (fermatWidths9 ++ (fermatWidths10 ++ (fermatWidths11)))))))))))

private theorem fermat_row {w : ℕ} (h : w ∈ fermatWidths) : ¬ (candidate w).Prime := by
  simp only [fermatWidths,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact fermat_chunk0 h
  · exact fermat_chunk1 h
  · exact fermat_chunk2 h
  · exact fermat_chunk3 h
  · exact fermat_chunk4 h
  · exact fermat_chunk5 h
  · exact fermat_chunk6 h
  · exact fermat_chunk7 h
  · exact fermat_chunk8 h
  · exact fermat_chunk9 h
  · exact fermat_chunk10 h
  · exact fermat_chunk11 h

private def orderWidths : List ℕ := [
  4, 16, 24, 30, 54, 96, 178, 274, 6
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem order_row {w e : ℕ} (h : w ∈ orderWidths) (he : e%8=4)
    (avoid : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → e%(2*d)≠d)
    (hp : (candidate w).Prime) (hd : candidate w ∣ 1+5^e) : False := by
  simp only [orderWidths,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact odd_check (f:=2) (k:=5) he hp hd (by decide +kernel)
  · exact odd_check (f:=9) (k:=7) he hp hd (by decide +kernel)
  · exact odd_check (f:=14) (k:=6) he hp hd (by decide +kernel)
  · exact odd_check (f:=18) (k:=4) he hp hd (by decide +kernel)
  · exact odd_check (f:=32) (k:=4) he hp hd (by decide +kernel)
  · exact odd_check (f:=55) (k:=8) he hp hd (by decide +kernel)
  · exact odd_check (f:=104) (k:=4) he hp hd (by decide +kernel)
  · exact odd_check (f:=159) (k:=4) he hp hd (by decide +kernel)
  · exact small_check (f:=4) (q:=7) (j:=1) he avoid hp hd (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem coverage :
    ((List.range 600).map (fun j => 2*(j+1))).all
      (fun w => ((divisorRows.map Prod.fst ++ fermatWidths) ++ orderWidths).contains w) = true := by
  decide +kernel

/-- Above the certified finite range, the surviving prime must obey both order tests. -/
private def candidateConditions (w e : ℕ) : Prop :=
  Even w ∧ 1200 < w ∧
    (∀ k m, candidate w-1=2^k*m → Odd m → (5:ZMod (candidate w))^(4*m) = -1) ∧
    (∀ q j m, q.Prime → q≠2 → q≤70 → candidate w-1=q^j*m →
      (5:ZMod (candidate w))^m = 1)

def H1 : Prop := ∀ e w : ℕ, e%8=4 →
  (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → e%(2*d)≠d) →
  (candidate w).Prime → candidate w ∣ 1+5^e → candidateConditions w e

/-- Certified finite sieve and general necessary order tests. -/
theorem verified_H1 : H1 := by
  intro e w he avoid hp hd
  obtain ⟨evenW,lowerW,_⟩ := smoothShape hp
  refine ⟨evenW,?_,?_,?_⟩
  · by_contra! upperW
    have hwmod := Nat.even_iff.mp evenW
    have hw : w ∈ (List.range 600).map (fun j => 2*(j+1)) :=
      List.mem_map.mpr ⟨w/2-1,List.mem_range.mpr (by omega),by omega⟩
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp coverage w hw)
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact divisor_row h hp
      · exact fermat_row h hp
    · exact order_row h he avoid hp hd
  · intro k m fac hm
    have large : 5 < candidate w := (smoothShape hp).2.2
    exact odd_part_test hp (by omega) he hd fac hm
  · intro q j m hq hq2 hq70 fac
    exact removed_prime_test hp hq hq2 (by omega) hd
      (small_prime_not_dvd he avoid hq hq2 hq70) fac

def H2 : Prop := ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ w : ℕ,
  (candidate w).Prime → candidate w ∣ 1+5^n.factorization 5 →
    candidateConditions w (n.factorization 5) → w ≤ W

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro finite tail
  obtain ⟨bound,hbound⟩ := tail
  refine ⟨bound,?_⟩
  intro n hn sole high evenFive avoid oddTwo mod14 bits residues mod8 d313 d157 d79 mod52 w hp hd
  exact hbound n hn sole high evenFive avoid oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
    w hp hd (finite _ _ mod8 avoid hp hd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1_H2_R2
