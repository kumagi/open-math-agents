import PiData

/-! Exact bounded digit values for the self-power sine. -/

namespace SelfPowerSine

open Real
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem digit_2 : ⌊((2:ℕ):ℝ)^((2:ℕ)+1)/(2*π)⌋ % ((2:ℕ):ℤ) = 1 := by
  refine (digit_of_pi_bounds (n := 2) (z := 1) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_3 : ⌊((3:ℕ):ℝ)^((3:ℕ)+1)/(2*π)⌋ % ((3:ℕ):ℤ) = 0 := by
  refine (digit_of_pi_bounds (n := 3) (z := 12) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_4 : ⌊((4:ℕ):ℝ)^((4:ℕ)+1)/(2*π)⌋ % ((4:ℕ):ℤ) = 2 := by
  refine (digit_of_pi_bounds (n := 4) (z := 162) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_5 : ⌊((5:ℕ):ℝ)^((5:ℕ)+1)/(2*π)⌋ % ((5:ℕ):ℤ) = 1 := by
  refine (digit_of_pi_bounds (n := 5) (z := 2486) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_6 : ⌊((6:ℕ):ℝ)^((6:ℕ)+1)/(2*π)⌋ % ((6:ℕ):ℤ) = 3 := by
  refine (digit_of_pi_bounds (n := 6) (z := 44553) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_7 : ⌊((7:ℕ):ℝ)^((7:ℕ)+1)/(2*π)⌋ % ((7:ℕ):ℤ) = 6 := by
  refine (digit_of_pi_bounds (n := 7) (z := 917496) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_8 : ⌊((8:ℕ):ℝ)^((8:ℕ)+1)/(2*π)⌋ % ((8:ℕ):ℤ) = 6 := by
  refine (digit_of_pi_bounds (n := 8) (z := 21361414) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_9 : ⌊((9:ℕ):ℝ)^((9:ℕ)+1)/(2*π)⌋ % ((9:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 9) (z := 554938972) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_10 : ⌊((10:ℕ):ℝ)^((10:ℕ)+1)/(2*π)⌋ % ((10:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 10) (z := 15915494309) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_11 : ⌊((11:ℕ):ℝ)^((11:ℕ)+1)/(2*π)⌋ % ((11:ℕ):ℤ) = 6 := by
  refine (digit_of_pi_bounds (n := 11) (z := 499496389695) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_12 : ⌊((12:ℕ):ℝ)^((12:ℕ)+1)/(2*π)⌋ % ((12:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 12) (z := 17028497513325) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_13 : ⌊((13:ℕ):ℝ)^((13:ℕ)+1)/(2*π)⌋ % ((13:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 13) (z := 626652914597342) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_14 : ⌊((14:ℕ):ℝ)^((14:ℕ)+1)/(2*π)⌋ % ((14:ℕ):ℤ) = 8 := by
  refine (digit_of_pi_bounds (n := 14) (z := 24759431395418140) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_15 : ⌊((15:ℕ):ℝ)^((15:ℕ)+1)/(2*π)⌋ % ((15:ℕ):ℤ) = 3 := by
  refine (digit_of_pi_bounds (n := 15) (z := 1045394658057814923) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_16 : ⌊((16:ℕ):ℝ)^((16:ℕ)+1)/(2*π)⌋ % ((16:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 16) (z := 46974248052512019623) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_17 : ⌊((17:ℕ):ℝ)^((17:ℕ)+1)/(2*π)⌋ % ((17:ℕ):ℤ) = 16 := by
  refine (digit_of_pi_bounds (n := 17) (z := 2238209405665356870752) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_18 : ⌊((18:ℕ):ℝ)^((18:ℕ)+1)/(2*π)⌋ % ((18:ℕ):ℤ) = 15 := by
  refine (digit_of_pi_bounds (n := 18) (z := 112719156085697607491271) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_19 : ⌊((19:ℕ):ℝ)^((19:ℕ)+1)/(2*π)⌋ % ((19:ℕ):ℤ) = 4 := by
  refine (digit_of_pi_bounds (n := 19) (z := 5982630086461583128568508) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_20 : ⌊((20:ℕ):ℝ)^((20:ℕ)+1)/(2*π)⌋ % ((20:ℕ):ℤ) = 2 := by
  refine (digit_of_pi_bounds (n := 20) (z := 333772107215054487198386122) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_21 : ⌊((21:ℕ):ℝ)^((21:ℕ)+1)/(2*π)⌋ % ((21:ℕ):ℤ) = 2 := by
  refine (digit_of_pi_bounds (n := 21) (z := 19527408692834017416061119578) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_22 : ⌊((22:ℕ):ℝ)^((22:ℕ)+1)/(2*π)⌋ % ((22:ℕ):ℤ) = 16 := by
  refine (digit_of_pi_bounds (n := 22) (z := 1195478556621557633220196768218) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_23 : ⌊((23:ℕ):ℝ)^((23:ℕ)+1)/(2*π)⌋ % ((23:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 23) (z := 76434283013702529526147656776271) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_24 : ⌊((24:ℕ):ℝ)^((24:ℕ)+1)/(2*π)⌋ % ((24:ℕ):ℤ) = 17 := by
  refine (digit_of_pi_bounds (n := 24) (z := 5094495399941562873627080546962745) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_25 : ⌊((25:ℕ):ℝ)^((25:ℕ)+1)/(2*π)⌋ % ((25:ℕ):ℤ) = 18 := by
  refine (digit_of_pi_bounds (n := 25) (z := 353394964607057406366949522108532293) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_26 : ⌊((26:ℕ):ℝ)^((26:ℕ)+1)/(2*π)⌋ % ((26:ℕ):ℤ) = 12 := by
  refine (digit_of_pi_bounds (n := 26) (z := 25474198397824090872058776012888208996) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_27 : ⌊((27:ℕ):ℝ)^((27:ℕ)+1)/(2*π)⌋ % ((27:ℕ):ℤ) = 23 := by
  refine (digit_of_pi_bounds (n := 27) (z := 1905484972547511156119536635949099697027) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_28 : ⌊((28:ℕ):ℝ)^((28:ℕ)+1)/(2*π)⌋ % ((28:ℕ):ℤ) = 25 := by
  refine (digit_of_pi_bounds (n := 28) (z := 147707667655546387103067129606601706330673) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_29 : ⌊((29:ℕ):ℝ)^((29:ℕ)+1)/(2*π)⌋ % ((29:ℕ):ℤ) = 5 := by
  refine (digit_of_pi_bounds (n := 29) (z := 11851138363942386064654466850980785133323667) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_30 : ⌊((30:ℕ):ℝ)^((30:ℕ)+1)/(2*π)⌋ % ((30:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 30) (z := 983057742349493007470411101571285970149334939) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_31 : ⌊((31:ℕ):ℝ)^((31:ℕ)+1)/(2*π)⌋ % ((31:ℕ):ℤ) = 17 := by
  refine (digit_of_pi_bounds (n := 31) (z := 84215946559428168330066093288728157241286443404) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_32 : ⌊((32:ℕ):ℝ)^((32:ℕ)+1)/(2*π)⌋ % ((32:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 32) (z := 7443366717379574712785210577529793186587504585929) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_33 : ⌊((33:ℕ):ℝ)^((33:ℕ)+1)/(2*π)⌋ % ((33:ℕ):ℤ) = 19 := by
  refine (digit_of_pi_bounds (n := 33) (z := 678100535731077751658333383391499571268372328972220) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_34 : ⌊((34:ℕ):ℝ)^((34:ℕ)+1)/(2*π)⌋ % ((34:ℕ):ℤ) = 26 := by
  refine (digit_of_pi_bounds (n := 34) (z := 63618324661820761670267294058706921540086148538694312) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_35 : ⌊((35:ℕ):ℝ)^((35:ℕ)+1)/(2*π)⌋ % ((35:ℕ):ℤ) = 24 := by
  refine (digit_of_pi_bounds (n := 35) (z := 6141433141133407927550747785178420002310789911623204944) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_36 : ⌊((36:ℕ):ℝ)^((36:ℕ)+1)/(2*π)⌋ % ((36:ℕ):ℤ) = 35 := by
  refine (digit_of_pi_bounds (n := 36) (z := 609554665987241289256418637257435900571309234668939714819) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_37 : ⌊((37:ℕ):ℝ)^((37:ℕ)+1)/(2*π)⌋ % ((37:ℕ):ℤ) = 36 := by
  refine (digit_of_pi_bounds (n := 37) (z := 62156370418921267498899349591361281255873569842301933771050) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_38 : ⌊((38:ℕ):ℝ)^((38:ℕ)+1)/(2*π)⌋ % ((38:ℕ):ℤ) = 32 := by
  refine (digit_of_pi_bounds (n := 38) (z := 6506993901408931214921424705589178382869386526225038244330398) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_39 : ⌊((39:ℕ):ℝ)^((39:ℕ)+1)/(2*π)⌋ % ((39:ℕ):ℤ) = 33 := by
  refine (digit_of_pi_bounds (n := 39) (z := 698882897183230663510862881713438235158802205838463811925685353) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_40 : ⌊((40:ℕ):ℝ)^((40:ℕ)+1)/(2*π)⌋ % ((40:ℕ):ℤ) = 9 := by
  refine (digit_of_pi_bounds (n := 40) (z := 76962608009235692951863134304745236090943540229182706983176483409) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_41 : ⌊((41:ℕ):ℝ)^((41:ℕ)+1)/(2*π)⌋ % ((41:ℕ):ℤ) = 4 := by
  refine (digit_of_pi_bounds (n := 41) (z := 8684445896190656931822403135490296122079159844388784598003493808453) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_42 : ⌊((42:ℕ):ℝ)^((42:ℕ)+1)/(2*π)⌋ % ((42:ℕ):ℤ) = 27 := by
  refine (digit_of_pi_bounds (n := 42) (z := 1003551394496891889875510144420630561296411953754893570137382151647243) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_43 : ⌊((43:ℕ):ℝ)^((43:ℕ)+1)/(2*π)⌋ % ((43:ℕ):ℤ) = 1 := by
  refine (digit_of_pi_bounds (n := 43) (z := 118694932318822583889111435525075801160050051223592794461861476762147919) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_44 : ⌊((44:ℕ):ℝ)^((44:ℕ)+1)/(2*π)⌋ % ((44:ℕ):ℤ) = 23 := by
  refine (digit_of_pi_bounds (n := 44) (z := 14361194812058049966351857556494367974902653473351989250516957268539818739) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_45 : ⌊((45:ℕ):ℝ)^((45:ℕ)+1)/(2*π)⌋ % ((45:ℕ):ℤ) = 13 := by
  refine (digit_of_pi_bounds (n := 45) (z := 1776624984711961118264906626288570111028732973244711602723284495263323173428) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_46 : ⌊((46:ℕ):ℝ)^((46:ℕ)+1)/(2*π)⌋ % ((46:ℕ):ℤ) = 16 := by
  refine (digit_of_pi_bounds (n := 46) (z := 224614723398957497557315541003507532016328119614782607264324361617055501077450) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_47 : ⌊((47:ℕ):ℝ)^((47:ℕ)+1)/(2*π)⌋ % ((47:ℕ):ℤ) = 15 := by
  refine (digit_of_pi_bounds (n := 47) (z := 29007968326919129401182366424426412424671009602041503591039871374443563062869262) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_48 : ⌊((48:ℕ):ℝ)^((48:ℕ)+1)/(2*π)⌋ % ((48:ℕ):ℤ) = 14 := by
  refine (digit_of_pi_bounds (n := 48) (z := 3825082117056700441355556382226344362074591157971705406682336760704968386911995902) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_49 : ⌊((49:ℕ):ℝ)^((49:ℕ)+1)/(2*π)⌋ % ((49:ℕ):ℤ) = 31 := by
  refine (digit_of_pi_bounds (n := 49) (z := 514782924821400614389786240215044270865793732510417688184382884367453592500728972694) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_50 : ⌊((50:ℕ):ℝ)^((50:ℕ)+1)/(2*π)⌋ % ((50:ℕ):ℤ) = 34 := by
  refine (digit_of_pi_bounds (n := 50) (z := 70678992921411481273389904421706458685674532622858578511179025864528923166141953822234) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_51 : ⌊((51:ℕ):ℝ)^((51:ℕ)+1)/(2*π)⌋ % ((51:ℕ):ℤ) = 43 := by
  refine (digit_of_pi_bounds (n := 51) (z := 9896218799846045251134708682540136060281869479225629591464853789086569768572885075345351) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_52 : ⌊((52:ℕ):ℝ)^((52:ℕ)+1)/(2*π)⌋ % ((52:ℕ):ℤ) = 11 := by
  refine (digit_of_pi_bounds (n := 52) (z := 1412528906972312197110911642559260026237463132359996661371068232264925750152169056925228871) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_53 : ⌊((53:ℕ):ℝ)^((53:ℕ)+1)/(2*π)⌋ % ((53:ℕ):ℤ) = 12 := by
  refine (digit_of_pi_bounds (n := 53) (z := 205455177530912629427957313704659301613275272484388597135623634747845715845490257254032452390) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_54 : ⌊((54:ℕ):ℝ)^((54:ℕ)+1)/(2*π)⌋ % ((54:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 54) (z := 30442262177435967887435148934617348911502086112839234306548843784381118797311815471953571193561) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_55 : ⌊((55:ℕ):ℝ)^((55:ℕ)+1)/(2*π)⌋ % ((55:ℕ):ℤ) = 11 := by
  refine (digit_of_pi_bounds (n := 55) (z := 4593362741156609017247396748144412062048336863103525758778657809881409948227743537647694403937921) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_56 : ⌊((56:ℕ):ℝ)^((56:ℕ)+1)/(2*π)⌋ % ((56:ℕ):ℤ) = 46 := by
  refine (digit_of_pi_bounds (n := 56) (z := 705566042669257854215007980700079030261817010886577493356647206035843424520956942405854323508207542) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_57 : ⌊((57:ℕ):ℝ)^((57:ℕ)+1)/(2*π)⌋ % ((57:ℕ):ℤ) = 8 := by
  refine (digit_of_pi_bounds (n := 57) (z := 110296507441597248346429812942783031466480343309290045435334078006858222865708510750894314433384757594) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_58 : ⌊((58:ℕ):ℝ)^((58:ℕ)+1)/(2*π)⌋ % ((58:ℕ):ℤ) = 21 := by
  refine (digit_of_pi_bounds (n := 58) (z := 17541702927123652824386314346448580375177904732717542412479375344824769406125811821903779099237956280079) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_59 : ⌊((59:ℕ):ℝ)^((59:ℕ)+1)/(2*π)⌋ % ((59:ℕ):ℤ) = 45 := by
  refine (digit_of_pi_bounds (n := 59) (z := 2837532406567444984829661891116647626359355504678451381107945562879253590149159190193080340607946320483388) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_60 : ⌊((60:ℕ):ℝ)^((60:ℕ)+1)/(2*π)⌋ % ((60:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 60) (z := 466709246262493015483273563016022119303670879803987680236104341132704393470959248578342692972652415424533467) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_61 : ⌊((61:ℕ):ℝ)^((61:ℕ)+1)/(2*π)⌋ % ((61:ℕ):ℤ) = 60 := by
  refine (digit_of_pi_bounds (n := 61) (z := 78031490453587090067676848065404755522641382933299023617251554390245205389662909757336206400468283054587703654) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_62 : ⌊((62:ℕ):ℝ)^((62:ℕ)+1)/(2*π)⌋ % ((62:ℕ):ℤ) = 31 := by
  refine (digit_of_pi_bounds (n := 62) (z := 13258566463772519712482673041230909952427138595564017794793065417683116682600205473830036988485140840599972363867) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_63 : ⌊((63:ℕ):ℝ)^((63:ℕ)+1)/(2*π)⌋ % ((63:ℕ):ℤ) = 46 := by
  refine (digit_of_pi_bounds (n := 63) (z := 2288839272880588822090723715766452405063794717923902508645670182114788187004645398157416586891103280246900875698861) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_64 : ⌊((64:ℕ):ℝ)^((64:ℕ)+1)/(2*π)⌋ % ((64:ℕ):ℤ) = 15 := by
  refine (digit_of_pi_bounds (n := 64) (z := 401345539449194926971536946899642051886893402244860705085162010371834166590153251378050350837961741122627343432098255) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_65 : ⌊((65:ℕ):ℝ)^((65:ℕ)+1)/(2*π)⌋ % ((65:ℕ):ℤ) = 23 := by
  refine (digit_of_pi_bounds (n := 65) (z := 71466361209554162734335889807701697471756515587908677529362816450216241148926968674168985523870864983112871007557935003) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_66 : ⌊((66:ℕ):ℝ)^((66:ℕ)+1)/(2*π)⌋ % ((66:ℕ):ℤ) = 3 := by
  refine (digit_of_pi_bounds (n := 66) (z := 12920038653096087310758085312949827006298211380372144324197012120846695624763122654283172436154214722649180916902424906201) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_67 : ⌊((67:ℕ):ℝ)^((67:ℕ)+1)/(2*π)⌋ % ((67:ℕ):ℤ) = 22 := by
  refine (digit_of_pi_bounds (n := 67) (z := 2370864398860930087444119348815739027729901911398125215389191228646893825140882541284926203172637031733081320482381579845621) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_68 : ⌊((68:ℕ):ℝ)^((68:ℕ)+1)/(2*π)⌋ % ((68:ℕ):ℤ) = 5 := by
  refine (digit_of_pi_bounds (n := 68) (z := 441504473490677685092077455379508363821308423107686979752781748276150833114051642214771813622118432380613831782672375313481129) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_69 : ⌊((69:ℕ):ℝ)^((69:ℕ)+1)/(2*π)⌋ % ((69:ℕ):ℤ) = 46 := by
  refine (digit_of_pi_bounds (n := 69) (z := 83417368088820379696609422968892225295318385249228864176310583128726831217598042797382036226599752716742983537433932869272304168) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_70 : ⌊((70:ℕ):ℝ)^((70:ℕ)+1)/(2*π)⌋ % ((70:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 70) (z := 15987515283390441385145174173254085334203530347383316170318849016347502061237132654656454163197922800746418008169335818264790570627) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_71 : ⌊((71:ℕ):ℝ)^((71:ℕ)+1)/(2*π)⌋ % ((71:ℕ):ℤ) = 66 := by
  refine (digit_of_pi_bounds (n := 71) (z := 3107572284238488111386965895563016824729675526066757333950438136052075643692413271832079794025062464906315255895333106780237247426337) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_72 : ⌊((72:ℕ):ℝ)^((72:ℕ)+1)/(2*π)⌋ % ((72:ℕ):ℤ) = 61 := by
  refine (digit_of_pi_bounds (n := 72) (z := 612480647835216031249892578748013126839879741095110584460785125319786577068240258506580818832298383765621873031114076707257028885531253) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_73 : ⌊((73:ℕ):ℝ)^((73:ℕ)+1)/(2*π)⌋ % ((73:ℕ):ℤ) = 32 := by
  refine (digit_of_pi_bounds (n := 73) (z := 122380375259391354148652760673096273365513639141198266171503409540779548982186022437791087746076697251442325489519195090364987211671845746) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_74 : ⌊((74:ℕ):ℝ)^((74:ℕ)+1)/(2*π)⌋ % ((74:ℕ):ℤ) = 17 := by
  refine (digit_of_pi_bounds (n := 74) (z := 24785581444394412782456810004714056527725639615626093317491379697259102485892879232037480751253519505453022410868657420695533518197765203363) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_75 : ⌊((75:ℕ):ℝ)^((75:ℕ)+1)/(2*π)⌋ % ((75:ℕ):ℤ) = 52 := by
  refine (digit_of_pi_bounds (n := 75) (z := 5087168811585207280836070601902855522896175227833325848508404110724090180500314154887016468132146682998231702669530143058328754068260931588052) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_76 : ⌊((76:ℕ):ℝ)^((76:ℕ)+1)/(2*π)⌋ % ((76:ℕ):ℤ) = 72 := by
  refine (digit_of_pi_bounds (n := 76) (z := 1057953883905993355371679217100151718846967429445985829901888632520770230386881634607483554975393898564239575182797250283932153533958253866724016) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_77 : ⌊((77:ℕ):ℝ)^((77:ℕ)+1)/(2*π)⌋ % ((77:ℕ):ℤ) = 67 := by
  refine (digit_of_pi_bounds (n := 77) (z := 222893136266536135463913046558026930076240222792979984334426807803395381359169953296873237830959453119917221784380603170626853335318837624177583020) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_78 : ⌊((78:ℕ):ℝ)^((78:ℕ)+1)/(2*π)⌋ % ((78:ℕ):ℤ) = 38 := by
  refine (digit_of_pi_bounds (n := 78) (z := 47565683765358318895886999485926058245855927396348355063329991501889244665312319888118819659988852496161721450210848473701213022116076758014299830060) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_79 : ⌊((79:ℕ):ℝ)^((79:ℕ)+1)/(2*π)⌋ % ((79:ℕ):ℤ) = 68 := by
  refine (digit_of_pi_bounds (n := 79) (z := 10279865557173340416116818791707814525604818242333027784343352281237330399317340077781848195240812595567379156623005186855926942484891451882778097287762) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_80 : ⌊((80:ℕ):ℝ)^((80:ℕ)+1)/(2*π)⌋ % ((80:ℕ):ℤ) = 53 := by
  refine (digit_of_pi_bounds (n := 80) (z := 2249619552375088559015994213432591998513731852043081259314827390923292023542044537342421925529804788343411365194665574117649161144667634529195135363227093) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_81 : ⌊((81:ℕ):ℝ)^((81:ℕ)+1)/(2*π)⌋ % ((81:ℕ):ℤ) = 78 := by
  refine (digit_of_pi_bounds (n := 81) (z := 498415660556365886380514178608126789780553343696547902530478444439721232561874956338478280437624566847232851613294955381220643788059022297023417744387167979) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_82 : ⌊((82:ℕ):ℝ)^((82:ℕ)+1)/(2*π)⌋ % ((82:ℕ):ℤ) = 6 := by
  refine (digit_of_pi_bounds (n := 82) (z := 111781486193275707200659800070467238830571133539664745822062974405644699894220810109127606205156069835030327824867227262215725574887833073334475190172125502992) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_83 : ⌊((83:ℕ):ℝ)^((83:ℕ)+1)/(2*π)⌋ % ((83:ℕ):ℤ) = 5 := by
  refine (digit_of_pi_bounds (n := 83) (z := 25373471585182674344174631970297381510258208808130502313259439182470206808385487631093813166611918473303228843130058964627217012034488587823555688188694795600612) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_84 : ⌊((84:ℕ):ℝ)^((84:ℕ)+1)/(2*π)⌋ % ((84:ℕ):ℤ) = 42 := by
  refine (digit_of_pi_bounds (n := 84) (z := 5828535512337805656249578160152252773407899554126334303225009353616010066573845495447211222814434374605560885042233893829208105479734749991107148168913055106562310) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_85 : ⌊((85:ℕ):ℝ)^((85:ℕ)+1)/(2*π)⌋ % ((85:ℕ):ℤ) = 39 := by
  refine (digit_of_pi_bounds (n := 85) (z := 1354714387174335342740903976544505365459470206157113742349842768362897659835181111156165092377480105927741390838955191617115294463972337367709324469751835825048342024) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_86 : ⌊((86:ℕ):ℝ)^((86:ℕ)+1)/(2*π)⌋ % ((86:ℕ):ℤ) = 39 := by
  refine (digit_of_pi_bounds (n := 86) (z := 318555706895327660934305219474869553466634298292784899126619880117372414682506616588682623291078511892314350913201228520263633619000969203347512478666334341778656099095) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_87 : ⌊((87:ℕ):ℝ)^((87:ℕ)+1)/(2*π)⌋ % ((87:ℕ):ℤ) = 65 := by
  refine (digit_of_pi_bounds (n := 87) (z := 75772979050905354386298304941945990555820433624904420883545673532250731301913386954008689472178441542623879305458276921674718956907818446413003349091505223609761568916217) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_88 : ⌊((88:ℕ):ℝ)^((88:ℕ)+1)/(2*π)⌋ % ((88:ℕ):ℤ) = 10 := by
  refine (digit_of_pi_bounds (n := 88) (z := 18229634154526734393928757023166758216153759019664554098996696154422488856693381927755926218903399196972367004332015181453006295050290178727534400930941965043559468208513450) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_89 : ⌊((89:ℕ):ℝ)^((89:ℕ)+1)/(2*π)⌋ % ((89:ℕ):ℤ) = 11 := by
  refine (digit_of_pi_bounds (n := 89) (z := 4435276809218736469626571766047267102398246224266082723616112367247294126002759634888874716366292666887643120781034521573306529861747727656184391737577841892794154226269940507) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_90 : ⌊((90:ℕ):ℝ)^((90:ℕ)+1)/(2*π)⌋ % ((90:ℕ):ℤ) = 3 := by
  refine (digit_of_pi_bounds (n := 90) (z := 1091160134381823303152997613292774165288726566495096401460926275821670821011058986025889536821855955042367050489359509974670568790174539671472438302363939843825622419206524711693) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_91 : ⌊((91:ℕ):ℝ)^((91:ℕ)+1)/(2*π)⌋ % ((91:ℕ):ℤ) = 70 := by
  refine (digit_of_pi_bounds (n := 91) (z := 271411487463598834410212920302007925656440011497047291386864713531573927921026736373015951328006719257477702473964547864044692859426033830358215481612818224740660469061323537746868) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_92 : ⌊((92:ℕ):ℝ)^((92:ℕ)+1)/(2*π)⌋ % ((92:ℕ):ℤ) = 30 := by
  refine (digit_of_pi_bounds (n := 92) (z := 68247708623756448036490317006911427312623644743515345409626433230766323413863069428230653209918934849625685354646926121659085524166783375507224369002383747571583997276163985846280074) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_93 : ⌊((93:ℕ):ℝ)^((93:ℕ)+1)/(2*π)⌋ % ((93:ℕ):ℤ) = 46 := by
  refine (digit_of_pi_bounds (n := 93) (z := 17346717095410835025281660892264356768850439595204955101190480106112166325144217084143764692389505458700026285302910013057835710349465778011014872967829709462823721747291268120688231677) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_94 : ⌊((94:ℕ):ℝ)^((94:ℕ)+1)/(2*π)⌋ % ((94:ℕ):ℤ) = 50 := by
  refine (digit_of_pi_bounds (n := 94) (z := 4456215897198151991369695416985421056798688244128626560809731028513349983351328661241616655204890803451444259718031162827117741489669197878648788988171539871119424873384633320021116433642) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_95 : ⌊((95:ℕ):ℝ)^((95:ℕ)+1)/(2*π)⌋ % ((95:ℕ):ℤ) = 7 := by
  refine (digit_of_pi_bounds (n := 95) (z := 1156874475961559886529481057849670853760154392677869085283759189460195423317577537855716135384036237891365448289321292162640007966078934261791789268145273632837284129841772462765239426154282) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_96 : ⌊((96:ℕ):ℝ)^((96:ℕ)+1)/(2*π)⌋ % ((96:ℕ):ℤ) = 17 := by
  refine (digit_of_pi_bounds (n := 96) (z := 303479763172270180228997608652078788717343788443237372196864764410489248335855140327761777804368657581585595505179737179411899702509442598539291432552450595526224606093032911333346403177415729) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_97 : ⌊((97:ℕ):ℝ)^((97:ℕ)+1)/(2*π)⌋ % ((97:ℕ):ℤ) = 78 := by
  refine (digit_of_pi_bounds (n := 97) (z := 80435930414973491890240674495737453710960458573399108084873261991995761742871639246121692268063184490083292215934155037964032712410780955213238413434730677405007217076987297208016516683377192676) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_98 : ⌊((98:ℕ):ℝ)^((98:ℕ)+1)/(2*π)⌋ % ((98:ℕ):ℤ) = 21 := by
  refine (digit_of_pi_bounds (n := 98) (z := 21537814154389669570781440206223298231493782121320703919836500247955257129013880360341966998721196435817503216508303191394291349256261048729113824264482935944535820302183049924692972474263844779911) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_99 : ⌊((99:ℕ):ℝ)^((99:ℕ)+1)/(2*π)⌋ % ((99:ℕ):ℤ) = 45 := by
  refine (digit_of_pi_bounds (n := 99) (z := 5825585644513405418672448862573181849083880567892228449485523945276203982470602031814736613429556470597668697715063827290365333105899109754180265596437976790561589634637372269990088549455001073173362) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

theorem digit_100 : ⌊((100:ℕ):ℝ)^((100:ℕ)+1)/(2*π)⌋ % ((100:ℕ):ℤ) = 28 := by
  refine (digit_of_pi_bounds (n := 100) (z := 1591549430918953357688837633725143620344596457404564487476673440588967976342265350901138027662530859560728427267579580368929118461145786528779674107316998392292399669374090775730777463969253076887173928) pi_interval.1 pi_interval.2
    (by norm_num [piHi]) (by norm_num [piLo])).trans ?_
  decide +kernel

end SelfPowerSine

#print axioms SelfPowerSine.digit_100
