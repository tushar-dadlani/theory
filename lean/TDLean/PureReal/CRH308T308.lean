/-
  TDLean.PureReal.CRH308T308 -- **H281: the table of the RH-to-308 assembly, with no axioms at all** (the part of
  `TDLean.Constructive.CxRH308A` that does not need the zero lists): Turing's rectangles `rT344` and `rW308`, the boundary
  lower bound `lowW308`, the 143 zero intervals `azW`/`bzW` and margins `eW` below `308`, their side conditions `condW`
  (a proposition, one `decide`), the 286 points `zsW3` (zeros and conjugates) and their properties, and the row test
  `keyRowW` of the pairwise `1/8` separation (checked in `CRH308K0308`–`CRH308K12308`).

  Guards: `TDLean/Audit/PureRealWave328.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRHPrep308
import TDLean.PureReal.CRH51LZ308
import TDLean.PureReal.CTuringInst308
import TDLean.PureReal.CWinding308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

set_option maxRecDepth 20000

/-- **Turing's rectangle** `[−95/2, 48] × [154, 172]` in `w = s/2` (`s`-heights `308`, `344`). -/
def rT344 : Rct := ⟨-(Q.frac (Z.ofNat 95) 1), qn 48, qn 154, qn 172, by decide, by decide⟩

theorem rT344_bd : rT344.Bd 173 := ⟨by decide, by decide, by decide, by decide⟩

/-- `i − 143 < 143` for `143 ≤ i < 286`. -/
theorem w3_sub_lt {i : Nat} (h1 : ¬ i < 143) (h2 : i < 286) : i - 143 < 143 :=
  Nat.lt_of_add_lt_add_left (n := 143) ((TDLean.Factor.Pure.add_sub_of_le' (Nat.ge_of_not_lt h1)).symm ▸ h2)

/-- `rT344` lies in the disc `‖z − (¼ + 163i)‖ ≤ 454/8`. -/
theorem hinT3 : ∀ z, rT344.In z → R.Le (n1 (z + -ctr (invSucc 3) (163 : Q))) (R.ofQ (qn (453 + 1) * invSucc 7)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := (Q.frac (Z.ofNat 191) 3))
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := (163 : Q)) (e := (9 : Q)) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

theorem hcT3 : R.Le (n1 (ctr (invSucc 3) rT344.y2)) (R.ofQ (qn 173)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.le_of_eqv (R.abs_ofQ_eqv _)))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))

/-! ## The 286 zeros below `308` -/

/-- Turing's whole rectangle `[−95/2, 48] × [−154, 154]` (the box below `rT344`). -/
abbrev rW308 : Rct := rLow rT344 (by decide : Q.Lt 0 rT344.y1)

theorem rW308_bd : rW308.Bd 173 := rLow_bd rT344_bd _

local notation "cT3" => cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3

/-- The boundary lower bound of `ξ` on `rW₃₀₈` (`xi_low_wide`, as in `turing_344`). -/
theorem lowW308 : BdLowF rW308 Xi cT3 :=
  (xi_low_wide rT344_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre154 zre172).2.1

/-- `rW₃₀₈` lies in the disc `‖z − 1/4‖ ≤ 807/4`. -/
theorem hinW3 : ∀ z, rW308.In z → R.Le (n1 (z + -ctr (invSucc 3) 0)) (R.ofQ (qn (806 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := (Q.frac (Z.ofNat 191) 3))
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := 0) (e := 154) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- The left ends of the 143 intervals below `308` (in `t`). -/
def azW : Nat → Q
  | 0 => (Q.frac (Z.ofNat 14) 0)
  | 1 => (Q.frac (Z.ofNat 21) 0)
  | 2 => (Q.frac (Z.ofNat 25) 0)
  | 3 => (Q.frac (Z.ofNat 30) 0)
  | 4 => (Q.frac (Z.ofNat 32) 0)
  | 5 => (Q.frac (Z.ofNat 37) 0)
  | 6 => (Q.frac (Z.ofNat 40) 0)
  | 7 => (Q.frac (Z.ofNat 43) 0)
  | 8 => (Q.frac (Z.ofNat 47) 0)
  | 9 => (Q.frac (Z.ofNat 49) 0)
  | 10 => (Q.frac (Z.ofNat 52) 0)
  | 11 => (Q.frac (Z.ofNat 111) 1)
  | 12 => (Q.frac (Z.ofNat 117) 1)
  | 13 => (Q.frac (Z.ofNat 121) 1)
  | 14 => (Q.frac (Z.ofNat 129) 1)
  | 15 => (Q.frac (Z.ofNat 133) 1)
  | 16 => (Q.frac (Z.ofNat 69) 0)
  | 17 => (Q.frac (Z.ofNat 143) 1)
  | 18 => (Q.frac (Z.ofNat 75) 0)
  | 19 => (Q.frac (Z.ofNat 77) 0)
  | 20 => (Q.frac (Z.ofNat 157) 1)
  | 21 => (Q.frac (Z.ofNat 165) 1)
  | 22 => (Q.frac (Z.ofNat 169) 1)
  | 23 => (Q.frac (Z.ofNat 87) 0)
  | 24 => (Q.frac (Z.ofNat 177) 1)
  | 25 => (Q.frac (Z.ofNat 92) 0)
  | 26 => (Q.frac (Z.ofNat 94) 0)
  | 27 => (Q.frac (Z.ofNat 191) 1)
  | 28 => (Q.frac (Z.ofNat 98) 0)
  | 29 => (Q.frac (Z.ofNat 101) 0)
  | 30 => (Q.frac (Z.ofNat 207) 1)
  | 31 => (Q.frac (Z.ofNat 421) 3)
  | 32 => (Q.frac (Z.ofNat 107) 0)
  | 33 => (Q.frac (Z.ofNat 443) 3)
  | 34 => (Q.frac (Z.ofNat 447) 3)
  | 35 => (Q.frac (Z.ofNat 114) 0)
  | 36 => (Q.frac (Z.ofNat 116) 0)
  | 37 => (Q.frac (Z.ofNat 237) 1)
  | 38 => (Q.frac (Z.ofNat 121) 0)
  | 39 => (Q.frac (Z.ofNat 491) 3)
  | 40 => (Q.frac (Z.ofNat 124) 0)
  | 41 => (Q.frac (Z.ofNat 509) 3)
  | 42 => (Q.frac (Z.ofNat 259) 1)
  | 43 => (Q.frac (Z.ofNat 131) 0)
  | 44 => (Q.frac (Z.ofNat 533) 3)
  | 45 => (Q.frac (Z.ofNat 269) 1)
  | 46 => (Q.frac (Z.ofNat 138) 0)
  | 47 => (Q.frac (Z.ofNat 279) 1)
  | 48 => (Q.frac (Z.ofNat 141) 0)
  | 49 => (Q.frac (Z.ofNat 143) 0)
  | 50 => (Q.frac (Z.ofNat 583) 3)
  | 51 => (Q.frac (Z.ofNat 147) 0)
  | 52 => (Q.frac (Z.ofNat 599) 3)
  | 53 => (Q.frac (Z.ofNat 603) 3)
  | 54 => (Q.frac (Z.ofNat 611) 3)
  | 55 => (Q.frac (Z.ofNat 156) 0)
  | 56 => (Q.frac (Z.ofNat 315) 1)
  | 57 => (Q.frac (Z.ofNat 317) 1)
  | 58 => (Q.frac (Z.ofNat 161) 0)
  | 59 => (Q.frac (Z.ofNat 163) 0)
  | 60 => (Q.frac (Z.ofNat 331) 1)
  | 61 => (Q.frac (Z.ofNat 167) 0)
  | 62 => (Q.frac (Z.ofNat 675) 3)
  | 63 => (Q.frac (Z.ofNat 679) 3)
  | 64 => (Q.frac (Z.ofNat 173) 0)
  | 65 => (Q.frac (Z.ofNat 349) 1)
  | 66 => (Q.frac (Z.ofNat 176) 0)
  | 67 => (Q.frac (Z.ofNat 178) 0)
  | 68 => (Q.frac (Z.ofNat 359) 1)
  | 69 => (Q.frac (Z.ofNat 182) 0)
  | 70 => (Q.frac (Z.ofNat 369) 1)
  | 71 => (Q.frac (Z.ofNat 371) 1)
  | 72 => (Q.frac (Z.ofNat 187) 0)
  | 73 => (Q.frac (Z.ofNat 757) 3)
  | 74 => (Q.frac (Z.ofNat 767) 3)
  | 75 => (Q.frac (Z.ofNat 771) 3)
  | 76 => (Q.frac (Z.ofNat 195) 0)
  | 77 => (Q.frac (Z.ofNat 393) 1)
  | 78 => (Q.frac (Z.ofNat 791) 3)
  | 79 => (Q.frac (Z.ofNat 201) 0)
  | 80 => (Q.frac (Z.ofNat 809) 3)
  | 81 => (Q.frac (Z.ofNat 204) 0)
  | 82 => (Q.frac (Z.ofNat 821) 3)
  | 83 => (Q.frac (Z.ofNat 831) 3)
  | 84 => (Q.frac (Z.ofNat 419) 1)
  | 85 => (Q.frac (Z.ofNat 423) 1)
  | 86 => (Q.frac (Z.ofNat 853) 3)
  | 87 => (Q.frac (Z.ofNat 857) 3)
  | 88 => (Q.frac (Z.ofNat 216) 0)
  | 89 => (Q.frac (Z.ofNat 219) 0)
  | 90 => (Q.frac (Z.ofNat 441) 1)
  | 91 => (Q.frac (Z.ofNat 885) 3)
  | 92 => (Q.frac (Z.ofNat 895) 3)
  | 93 => (Q.frac (Z.ofNat 899) 3)
  | 94 => (Q.frac (Z.ofNat 909) 3)
  | 95 => (Q.frac (Z.ofNat 917) 3)
  | 96 => (Q.frac (Z.ofNat 231) 0)
  | 97 => (Q.frac (Z.ofNat 927) 3)
  | 98 => (Q.frac (Z.ofNat 467) 1)
  | 99 => (Q.frac (Z.ofNat 945) 3)
  | 100 => (Q.frac (Z.ofNat 475) 1)
  | 101 => (Q.frac (Z.ofNat 479) 1)
  | 102 => (Q.frac (Z.ofNat 241) 0)
  | 103 => (Q.frac (Z.ofNat 971) 3)
  | 104 => (Q.frac (Z.ofNat 244) 0)
  | 105 => (Q.frac (Z.ofNat 247) 0)
  | 106 => (Q.frac (Z.ofNat 248) 0)
  | 107 => (Q.frac (Z.ofNat 499) 1)
  | 108 => (Q.frac (Z.ofNat 1003) 3)
  | 109 => (Q.frac (Z.ofNat 253) 0)
  | 110 => (Q.frac (Z.ofNat 1021) 3)
  | 111 => (Q.frac (Z.ofNat 1025) 3)
  | 112 => (Q.frac (Z.ofNat 517) 1)
  | 113 => (Q.frac (Z.ofNat 1039) 3)
  | 114 => (Q.frac (Z.ofNat 1043) 3)
  | 115 => (Q.frac (Z.ofNat 527) 1)
  | 116 => (Q.frac (Z.ofNat 531) 1)
  | 117 => (Q.frac (Z.ofNat 533) 1)
  | 118 => (Q.frac (Z.ofNat 1071) 3)
  | 119 => (Q.frac (Z.ofNat 1079) 3)
  | 120 => (Q.frac (Z.ofNat 1085) 3)
  | 121 => (Q.frac (Z.ofNat 1093) 3)
  | 122 => (Q.frac (Z.ofNat 551) 1)
  | 123 => (Q.frac (Z.ofNat 1105) 3)
  | 124 => (Q.frac (Z.ofNat 278) 0)
  | 125 => (Q.frac (Z.ofNat 279) 0)
  | 126 => (Q.frac (Z.ofNat 1129) 3)
  | 127 => (Q.frac (Z.ofNat 283) 0)
  | 128 => (Q.frac (Z.ofNat 1139) 3)
  | 129 => (Q.frac (Z.ofNat 573) 1)
  | 130 => (Q.frac (Z.ofNat 1151) 3)
  | 131 => (Q.frac (Z.ofNat 579) 1)
  | 132 => (Q.frac (Z.ofNat 1167) 3)
  | 133 => (Q.frac (Z.ofNat 587) 1)
  | 134 => (Q.frac (Z.ofNat 1179) 3)
  | 135 => (Q.frac (Z.ofNat 591) 1)
  | 136 => (Q.frac (Z.ofNat 1191) 3)
  | 137 => (Q.frac (Z.ofNat 1199) 3)
  | 138 => (Q.frac (Z.ofNat 603) 1)
  | 139 => (Q.frac (Z.ofNat 605) 1)
  | 140 => (Q.frac (Z.ofNat 1219) 3)
  | 141 => (Q.frac (Z.ofNat 611) 1)
  | 142 => (Q.frac (Z.ofNat 307) 0)
  | _ => 0

/-- The right ends. -/
def bzW : Nat → Q
  | 0 => (Q.frac (Z.ofNat 15) 0)
  | 1 => (Q.frac (Z.ofNat 22) 0)
  | 2 => (Q.frac (Z.ofNat 26) 0)
  | 3 => (Q.frac (Z.ofNat 31) 0)
  | 4 => (Q.frac (Z.ofNat 33) 0)
  | 5 => (Q.frac (Z.ofNat 38) 0)
  | 6 => (Q.frac (Z.ofNat 41) 0)
  | 7 => (Q.frac (Z.ofNat 44) 0)
  | 8 => (Q.frac (Z.ofNat 97) 1)
  | 9 => (Q.frac (Z.ofNat 50) 0)
  | 10 => (Q.frac (Z.ofNat 107) 1)
  | 11 => (Q.frac (Z.ofNat 57) 0)
  | 12 => (Q.frac (Z.ofNat 60) 0)
  | 13 => (Q.frac (Z.ofNat 123) 1)
  | 14 => (Q.frac (Z.ofNat 66) 0)
  | 15 => (Q.frac (Z.ofNat 68) 0)
  | 16 => (Q.frac (Z.ofNat 141) 1)
  | 17 => (Q.frac (Z.ofNat 73) 0)
  | 18 => (Q.frac (Z.ofNat 153) 1)
  | 19 => (Q.frac (Z.ofNat 78) 0)
  | 20 => (Q.frac (Z.ofNat 80) 0)
  | 21 => (Q.frac (Z.ofNat 84) 0)
  | 22 => (Q.frac (Z.ofNat 171) 1)
  | 23 => (Q.frac (Z.ofNat 88) 0)
  | 24 => (Q.frac (Z.ofNat 179) 1)
  | 25 => (Q.frac (Z.ofNat 187) 1)
  | 26 => (Q.frac (Z.ofNat 95) 0)
  | 27 => (Q.frac (Z.ofNat 193) 1)
  | 28 => (Q.frac (Z.ofNat 199) 1)
  | 29 => (Q.frac (Z.ofNat 203) 1)
  | 30 => (Q.frac (Z.ofNat 104) 0)
  | 31 => (Q.frac (Z.ofNat 423) 3)
  | 32 => (Q.frac (Z.ofNat 215) 1)
  | 33 => (Q.frac (Z.ofNat 445) 3)
  | 34 => (Q.frac (Z.ofNat 449) 3)
  | 35 => (Q.frac (Z.ofNat 229) 1)
  | 36 => (Q.frac (Z.ofNat 233) 1)
  | 37 => (Q.frac (Z.ofNat 119) 0)
  | 38 => (Q.frac (Z.ofNat 243) 1)
  | 39 => (Q.frac (Z.ofNat 493) 3)
  | 40 => (Q.frac (Z.ofNat 249) 1)
  | 41 => (Q.frac (Z.ofNat 511) 3)
  | 42 => (Q.frac (Z.ofNat 130) 0)
  | 43 => (Q.frac (Z.ofNat 263) 1)
  | 44 => (Q.frac (Z.ofNat 535) 3)
  | 45 => (Q.frac (Z.ofNat 135) 0)
  | 46 => (Q.frac (Z.ofNat 277) 1)
  | 47 => (Q.frac (Z.ofNat 140) 0)
  | 48 => (Q.frac (Z.ofNat 283) 1)
  | 49 => (Q.frac (Z.ofNat 287) 1)
  | 50 => (Q.frac (Z.ofNat 585) 3)
  | 51 => (Q.frac (Z.ofNat 295) 1)
  | 52 => (Q.frac (Z.ofNat 601) 3)
  | 53 => (Q.frac (Z.ofNat 605) 3)
  | 54 => (Q.frac (Z.ofNat 613) 3)
  | 55 => (Q.frac (Z.ofNat 313) 1)
  | 56 => (Q.frac (Z.ofNat 158) 0)
  | 57 => (Q.frac (Z.ofNat 159) 0)
  | 58 => (Q.frac (Z.ofNat 323) 1)
  | 59 => (Q.frac (Z.ofNat 327) 1)
  | 60 => (Q.frac (Z.ofNat 166) 0)
  | 61 => (Q.frac (Z.ofNat 335) 1)
  | 62 => (Q.frac (Z.ofNat 677) 3)
  | 63 => (Q.frac (Z.ofNat 681) 3)
  | 64 => (Q.frac (Z.ofNat 347) 1)
  | 65 => (Q.frac (Z.ofNat 175) 0)
  | 66 => (Q.frac (Z.ofNat 353) 1)
  | 67 => (Q.frac (Z.ofNat 357) 1)
  | 68 => (Q.frac (Z.ofNat 180) 0)
  | 69 => (Q.frac (Z.ofNat 365) 1)
  | 70 => (Q.frac (Z.ofNat 185) 0)
  | 71 => (Q.frac (Z.ofNat 186) 0)
  | 72 => (Q.frac (Z.ofNat 375) 1)
  | 73 => (Q.frac (Z.ofNat 759) 3)
  | 74 => (Q.frac (Z.ofNat 769) 3)
  | 75 => (Q.frac (Z.ofNat 387) 1)
  | 76 => (Q.frac (Z.ofNat 783) 3)
  | 77 => (Q.frac (Z.ofNat 789) 3)
  | 78 => (Q.frac (Z.ofNat 793) 3)
  | 79 => (Q.frac (Z.ofNat 403) 1)
  | 80 => (Q.frac (Z.ofNat 811) 3)
  | 81 => (Q.frac (Z.ofNat 409) 1)
  | 82 => (Q.frac (Z.ofNat 411) 1)
  | 83 => (Q.frac (Z.ofNat 208) 0)
  | 84 => (Q.frac (Z.ofNat 839) 3)
  | 85 => (Q.frac (Z.ofNat 847) 3)
  | 86 => (Q.frac (Z.ofNat 427) 1)
  | 87 => (Q.frac (Z.ofNat 859) 3)
  | 88 => (Q.frac (Z.ofNat 865) 3)
  | 89 => (Q.frac (Z.ofNat 877) 3)
  | 90 => (Q.frac (Z.ofNat 221) 0)
  | 91 => (Q.frac (Z.ofNat 887) 3)
  | 92 => (Q.frac (Z.ofNat 897) 3)
  | 93 => (Q.frac (Z.ofNat 901) 3)
  | 94 => (Q.frac (Z.ofNat 455) 1)
  | 95 => (Q.frac (Z.ofNat 459) 1)
  | 96 => (Q.frac (Z.ofNat 463) 1)
  | 97 => (Q.frac (Z.ofNat 929) 3)
  | 98 => (Q.frac (Z.ofNat 935) 3)
  | 99 => (Q.frac (Z.ofNat 947) 3)
  | 100 => (Q.frac (Z.ofNat 238) 0)
  | 101 => (Q.frac (Z.ofNat 959) 3)
  | 102 => (Q.frac (Z.ofNat 965) 3)
  | 103 => (Q.frac (Z.ofNat 243) 0)
  | 104 => (Q.frac (Z.ofNat 977) 3)
  | 105 => (Q.frac (Z.ofNat 989) 3)
  | 106 => (Q.frac (Z.ofNat 993) 3)
  | 107 => (Q.frac (Z.ofNat 999) 3)
  | 108 => (Q.frac (Z.ofNat 1005) 3)
  | 109 => (Q.frac (Z.ofNat 1013) 3)
  | 110 => (Q.frac (Z.ofNat 511) 1)
  | 111 => (Q.frac (Z.ofNat 513) 1)
  | 112 => (Q.frac (Z.ofNat 1035) 3)
  | 113 => (Q.frac (Z.ofNat 260) 0)
  | 114 => (Q.frac (Z.ofNat 261) 0)
  | 115 => (Q.frac (Z.ofNat 1055) 3)
  | 116 => (Q.frac (Z.ofNat 1063) 3)
  | 117 => (Q.frac (Z.ofNat 1067) 3)
  | 118 => (Q.frac (Z.ofNat 268) 0)
  | 119 => (Q.frac (Z.ofNat 270) 0)
  | 120 => (Q.frac (Z.ofNat 1087) 3)
  | 121 => (Q.frac (Z.ofNat 547) 1)
  | 122 => (Q.frac (Z.ofNat 1103) 3)
  | 123 => (Q.frac (Z.ofNat 1107) 3)
  | 124 => (Q.frac (Z.ofNat 557) 1)
  | 125 => (Q.frac (Z.ofNat 559) 1)
  | 126 => (Q.frac (Z.ofNat 1131) 3)
  | 127 => (Q.frac (Z.ofNat 567) 1)
  | 128 => (Q.frac (Z.ofNat 285) 0)
  | 129 => (Q.frac (Z.ofNat 1147) 3)
  | 130 => (Q.frac (Z.ofNat 288) 0)
  | 131 => (Q.frac (Z.ofNat 1159) 3)
  | 132 => (Q.frac (Z.ofNat 292) 0)
  | 133 => (Q.frac (Z.ofNat 1175) 3)
  | 134 => (Q.frac (Z.ofNat 1181) 3)
  | 135 => (Q.frac (Z.ofNat 1183) 3)
  | 136 => (Q.frac (Z.ofNat 1193) 3)
  | 137 => (Q.frac (Z.ofNat 300) 0)
  | 138 => (Q.frac (Z.ofNat 1207) 3)
  | 139 => (Q.frac (Z.ofNat 1211) 3)
  | 140 => (Q.frac (Z.ofNat 305) 0)
  | 141 => (Q.frac (Z.ofNat 306) 0)
  | 142 => (Q.frac (Z.ofNat 1229) 3)
  | _ => 0

/-- The margins `1/(e+1)` of the points (`½`, and `¼` near the top). -/
def eW : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | 82 => 1
  | 83 => 1
  | 84 => 1
  | 85 => 1
  | 86 => 1
  | 87 => 1
  | 88 => 1
  | 89 => 1
  | 90 => 1
  | 91 => 1
  | 92 => 1
  | 93 => 1
  | 94 => 1
  | 95 => 1
  | 96 => 1
  | 97 => 1
  | 98 => 1
  | 99 => 1
  | 100 => 1
  | 101 => 1
  | 102 => 1
  | 103 => 1
  | 104 => 1
  | 105 => 1
  | 106 => 1
  | 107 => 1
  | 108 => 1
  | 109 => 1
  | 110 => 1
  | 111 => 1
  | 112 => 1
  | 113 => 1
  | 114 => 1
  | 115 => 1
  | 116 => 1
  | 117 => 1
  | 118 => 1
  | 119 => 1
  | 120 => 1
  | 121 => 1
  | 122 => 1
  | 123 => 1
  | 124 => 1
  | 125 => 1
  | 126 => 1
  | 127 => 1
  | 128 => 1
  | 129 => 1
  | 130 => 1
  | 131 => 1
  | 132 => 1
  | 133 => 1
  | 134 => 1
  | 135 => 1
  | 136 => 1
  | 137 => 1
  | 138 => 1
  | 139 => 1
  | 140 => 1
  | 141 => 1
  | 142 => 3
  | _ => 1

abbrev condW (a b : Q) (e : Nat) : Prop :=
    (((((((Q.Le 0 (a * invSucc 1) ∧ Q.Le (b * invSucc 1) (qn 154)) ∧ Q.Le ((b + -a) * invSucc 3 + invSucc 15) (invSucc e)) ∧
      Q.Le (Q.abs ((a + b) * invSucc 3)) (qn 173)) ∧ Q.Lt rW308.y1 ((a + b) * invSucc 3 + -invSucc e)) ∧
      Q.Lt ((a + b) * invSucc 3 + invSucc e) rW308.y2) ∧ Q.Le (Q.abs (-((a + b) * invSucc 3))) (qn 173)) ∧
      Q.Lt rW308.y1 (-((a + b) * invSucc 3) + -invSucc e)) ∧ Q.Lt (-((a + b) * invSucc 3) + invSucc e) rW308.y2

theorem condW_all : ∀ i, i < 143 → condW (azW i) (bzW i) (eW i) := by decide +kernel

theorem in_rW3 {z : C} (hre : z.re = R.ofQ (invSucc 3)) (h1 : R.Le (R.ofQ (-qn 154)) z.im) (h2 : R.Le z.im (R.ofQ (qn 154))) :
    rW308.In z :=
  ⟨⟨hre ▸ R.ofQ_le (by decide), hre ▸ R.ofQ_le (by decide)⟩,
   ⟨R.le_trans (R.ofQ_le (by decide)) h1, R.le_trans h2 (R.ofQ_le (by decide))⟩⟩

theorem condW_spec {a b : Q} {e : Nat} (h : condW a b e) : condW a b e := h

/-- The `ZPt` of a located zero, for `rW₃₀₈`. -/
def lzPtW {a b : Q} {e : Nat} (L : LZ a b) (h : condW a b e) : ZPt rW308 173 :=
  have c' := condW_spec h
  { z := wLine L.γ,
    hz := in_rW3 (lz_re L) (R.le_trans (R.ofQ_le (Q.le_trans (by decide) c'.1.1.1.1.1.1.1.1)) (lz_im_lo L))
      (R.le_trans (lz_im_hi L) (R.ofQ_le c'.1.1.1.1.1.1.1.2)),
    px := invSucc 3, py := (a + b) * invSucc 3, E0 := e, δ := (b + -a) * invSucc 3, c' := 15,
    hpx := by decide, hpy := c'.1.1.1.1.1.2, hx1 := Q.lt_of_lt_of_le (by decide : Q.Lt rW308.x1 (invSucc 3 + -(1 : Q))) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.invSucc_le_one e))),
    hx2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (Q.invSucc_le_one e)) (by decide : Q.Lt (invSucc 3 + (1 : Q)) rW308.x2), hy1 := c'.1.1.1.1.2, hy2 := c'.1.1.1.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by dsimp only [RE.ev]; pring)) (R.abs_of_nonneg' (R.le_refl _))))
      (im_dev (lz_im_lo L) (lz_im_hi L))) (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le (Q.le_refl _))),
    hdc := c'.1.1.1.1.1.1.2 }

/-- The `ZPt` of the conjugate zero, for `rW₃₀₈`. -/
def lzPtCW {a b : Q} {e : Nat} (L : LZ a b) (h : condW a b e) : ZPt rW308 173 :=
  have c' := condW_spec h
  { z := conj (wLine L.γ),
    hz := in_rW3 (lzC_re L) (R.le_trans (R.ofQ_le (Q.neg_le_neg' c'.1.1.1.1.1.1.1.2)) (lzC_im_lo L))
      (R.le_trans (lzC_im_hi L) (R.ofQ_le (Q.le_trans (Q.neg_le_neg' c'.1.1.1.1.1.1.1.1) (by decide)))),
    px := invSucc 3, py := -((a + b) * invSucc 3), E0 := e, δ := (b + -a) * invSucc 3, c' := 15,
    hpx := by decide, hpy := c'.1.1.2, hx1 := Q.lt_of_lt_of_le (by decide : Q.Lt rW308.x1 (invSucc 3 + -(1 : Q))) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.invSucc_le_one e))),
    hx2 := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) (Q.invSucc_le_one e)) (by decide : Q.Lt (invSucc 3 + (1 : Q)) rW308.x2), hy1 := c'.1.2, hy2 := c'.2,
    hδ := R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3))
      (.neg (.const (invSucc 3)))) (e2 := .const 0) fun _ => by dsimp only [RE.ev]; pring)) (R.abs_of_nonneg' (R.le_refl _))))
      (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (negq _)))
        (RE.eqv [(wLine L.γ).im, R.ofQ ((a + b) * invSucc 3)] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
          (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun _ => by dsimp only [RE.ev]; pring)))
        (R.le_of_eqv_of_le (R.abs_neg_eqv _) (im_dev (lz_im_lo L) (lz_im_hi L)))))
      (R.le_trans (R.le_of_eqv (zero_addW _)) (R.ofQ_le (Q.le_refl _))),
    hdc := c'.1.1.1.1.1.1.2 }

/-! ## The family: index `< 143` on the line, `143 ≤ index < 286` conjugates -/

def zsW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) (i : Nat) : ZPt rW308 173 :=
  if h : i < 143 then lzPtW (Ls i h) (condW_all i h)
  else if h2 : i < 286 then lzPtCW (Ls (i - 143) (w3_sub_lt h h2)) (condW_all (i - 143) (w3_sub_lt h h2))
  else lzPtW (Ls 0 (by decide)) (condW_all 0 (by decide))

theorem zsW3_lo (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (h : i < 143) : zsW3 Ls i = lzPtW (Ls i h) (condW_all i h) := by
  unfold zsW3; rw [dif_pos h]

theorem zsW3_hi (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (h1 : ¬ i < 143) (h2 : i < 286) :
    zsW3 Ls i = lzPtCW (Ls (i - 143) (w3_sub_lt h1 h2)) (condW_all (i - 143) (w3_sub_lt h1 h2)) := by
  unfold zsW3; rw [dif_neg h1, dif_pos h2]

def ivLoW (i : Nat) : Q := if i < 143 then azW i * invSucc 1 else -(bzW (i - 143) * invSucc 1)
def ivHiW (i : Nat) : Q := if i < 143 then bzW i * invSucc 1 else -(azW (i - 143) * invSucc 1)

theorem h0sW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) : ∀ i, i < 286 → Eqv (Xi (zsW3 Ls i).z) (ofR (R.ofQ 0)) := fun i hi => by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; exact xi_zero_lz _
  · rw [zsW3_hi Ls h hi]; exact xi_zero_lzC _

theorem imW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (hi : i < 286) :
    R.Le (R.ofQ (ivLoW i)) (zsW3 Ls i).z.im ∧ R.Le (zsW3 Ls i).z.im (R.ofQ (ivHiW i)) := by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; unfold ivLoW ivHiW; rw [if_pos h, if_pos h]; exact ⟨lz_im_lo _, lz_im_hi _⟩
  · rw [zsW3_hi Ls h hi]; unfold ivLoW ivHiW; rw [if_neg h, if_neg h]; exact ⟨lzC_im_lo _, lzC_im_hi _⟩

theorem reW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {i : Nat} (hi : i < 286) : (zsW3 Ls i).z.re = R.ofQ (invSucc 3) := by
  by_cases h : i < 143
  · rw [zsW3_lo Ls h]; rfl
  · rw [zsW3_hi Ls h hi]; rfl


/-- The separation test of index `i` against every `j` (one row of `keyW3`). -/
def keyRowW (i : Nat) : Bool :=
  decide (∀ j, j < 286 → i ≠ j → Q.Le (ivHiW i + invSucc 7) (ivLoW j) ∨ Q.Le (ivHiW j + invSucc 7) (ivLoW i))

end C

end TDLean.PureReal
