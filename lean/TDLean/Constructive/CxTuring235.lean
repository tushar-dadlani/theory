/-
  TDLean.Constructive.CxTuring235 -- **Turing's method at heights `200` and `235`: the exact zero count of `ξ` up to
  height `200`, and the Riemann hypothesis on Turing's rectangle** (W700).

  `turing_certify_wideF` (W694) on `rT235 = [−95/2, 48] × [100, 235/2]` (`w = s/2`, sides at `s`-heights `200` and
  `235`), with every hypothesis discharged: the boundary lower bounds by `xi_low_wide` from `Re ζ ≥ ½` on the segments
  (`zre100`, `zre1175`), the sides at `200` (`side200`, `far200`, W693–W694) and at `235` (`side235`, `far235`), the
  twenty zeros with `200 < t < 235` (`zsT2`, `h0sT2`, `hapT2`, `sumHT2_lo`), `∫_{100}^{235/2} Θ ≤ 4872` (`theta235`),
  the winding number (`hnz_of`) and the closing inequality (`crit_closeG`). Hence the zero count of `ξ` on
  `[−95/2, 48] × [−100, 100]` is `2πi·N` with `N ≤ 158` (`turing_235`). The `158` zeros of W584 (`zs200`, moved by
  `ZPt.widen`) give `≥ 158` (`wind_ge`), so **the count is exactly `158`** (`count_exact_W200`, without the direct
  winding computation `count_200` of W584), and every zero of `ξ` there has `Re w = 1/4` (`rh_upto_200T`: the zeros of
  `ζ` with `|Im s| ≤ 200`, `−95 ≤ Re s ≤ 96` are on the critical line).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringExact100
import TDLean.Constructive.CxCritClose
import TDLean.Constructive.CxTheta235
import TDLean.Constructive.CxZeroT235
import TDLean.Constructive.CxFar235

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- `rT235` lies in the disc `‖z − (¼ + 108.75i)‖ ≤ 452/8`. -/
theorem hinT2 : ∀ z, rT235.In z → R.Le (norm (z + -ctr (invSucc 3) ⟨435, 4, by decide⟩)) (R.ofQ (mq (451 + 1) * invSucc 7)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := ⟨435, 4, by decide⟩) (e := ⟨35, 4, by decide⟩) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

theorem hcT2 : R.Le (norm (ctr (invSucc 3) rT235.y2)) (R.ofQ (mq 118)) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.le_of_eqv (R.abs_ofQ_eqv _)))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by decide)))

/-- **Turing's method at heights `200` and `235`**: the zero count of `ξ` on `[−95/2, 48] × [−100, 100]` is at most
  `158`. -/
theorem turing_235 : ∃ N : Int, Eqv (xiCount (rLow_bd rT235_bd (by decide : Q.Lt 0 rT235.y1))
    (cXW 0 (4 ^ 48 - 1) (GLA (118 + 118)) 3)) (c2pi * ofR (R.ofQ (ofInt N))) ∧ N ≤ 158 := by
  obtain ⟨⟨γ0, h0a, h0b, h0c⟩, ⟨γ1, h1a, h1b, h1c⟩, ⟨γ2, h2a, h2b, h2c⟩, ⟨γ3, h3a, h3b, h3c⟩, ⟨γ4, h4a, h4b, h4c⟩, ⟨γ5, h5a, h5b, h5c⟩, ⟨γ6, h6a, h6b, h6c⟩, ⟨γ7, h7a, h7b, h7c⟩, ⟨γ8, h8a, h8b, h8c⟩, ⟨γ9, h9a, h9b, h9c⟩, ⟨γ10, h10a, h10b, h10c⟩, ⟨γ11, h11a, h11b, h11c⟩, ⟨γ12, h12a, h12b, h12c⟩, ⟨γ13, h13a, h13b, h13c⟩, ⟨γ14, h14a, h14b, h14c⟩, ⟨γ15, h15a, h15b, h15c⟩, ⟨γ16, h16a, h16b, h16c⟩, ⟨γ17, h17a, h17b, h17c⟩, ⟨γ18, h18a, h18b, h18c⟩, ⟨γ19, h19a, h19b, h19c⟩⟩ := zeros_new_235
  let Ls : ∀ i, i < 20 → LZ (azT2 i) (bzT2 i) := fun i hi => match i, hi with
    | 0, _ => ⟨γ0, h0a, h0b, h0c⟩
    | 1, _ => ⟨γ1, h1a, h1b, h1c⟩
    | 2, _ => ⟨γ2, h2a, h2b, h2c⟩
    | 3, _ => ⟨γ3, h3a, h3b, h3c⟩
    | 4, _ => ⟨γ4, h4a, h4b, h4c⟩
    | 5, _ => ⟨γ5, h5a, h5b, h5c⟩
    | 6, _ => ⟨γ6, h6a, h6b, h6c⟩
    | 7, _ => ⟨γ7, h7a, h7b, h7c⟩
    | 8, _ => ⟨γ8, h8a, h8b, h8c⟩
    | 9, _ => ⟨γ9, h9a, h9b, h9c⟩
    | 10, _ => ⟨γ10, h10a, h10b, h10c⟩
    | 11, _ => ⟨γ11, h11a, h11b, h11c⟩
    | 12, _ => ⟨γ12, h12a, h12b, h12c⟩
    | 13, _ => ⟨γ13, h13a, h13b, h13c⟩
    | 14, _ => ⟨γ14, h14a, h14b, h14c⟩
    | 15, _ => ⟨γ15, h15a, h15b, h15c⟩
    | 16, _ => ⟨γ16, h16a, h16b, h16c⟩
    | 17, _ => ⟨γ17, h17a, h17b, h17c⟩
    | 18, _ => ⟨γ18, h18a, h18b, h18c⟩
    | 19, _ => ⟨γ19, h19a, h19b, h19c⟩
    | k + 20, h => absurd h (by omega)
  have hlow := (xi_low_wide rT235_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre100 zre1175).1
  obtain ⟨nt, hnz⟩ := hnz_of rT235_bd (by decide) hlow (B0 := 109) (by decide) (by decide) hinT2
  refine turing_certify_wideF hh1_200 hhH_200 (zseg_low_of hh1_200 hhH_200 zseg200) side200
    hh1_235 hhH_235 (zseg_low_of hh1_235 hhH_235 zseg235) side235
    rT235_bd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (Nx := 48) (e := 3) (by decide) (by decide) (by decide) (Nat.le_refl _) zre100 zre1175
    (by decide) (by decide) (by decide) (n := 94) (by decide) (by decide) (Ba := 1) (Bb := 118) (by decide) (by decide) hcT2
    (K := 48) (by decide) (by decide) (kG := 0) (eG := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Bb2 := 96) (by decide) (by decide) (far200 (by decide) (by decide)) (far235 (by decide) (by decide))
    (by decide) (by decide) (B0 := 109) (by decide) (by decide) hinT2 20 (bigSq_bd (B0 := 109) (by decide) (by decide) _)
    (zsT2 Ls) (h0sT2 Ls) (A := 7) (hapT2 Ls) hnz 158 ?_
  refine crit_closeG (d := ⟨35, 2, by decide⟩) (u := ofInt (158 + 1) * (⟨35, 2, by decide⟩ * (qpiL + qpiL))) (by decide) (by decide) (by decide)
    (RE.eqv [] (e1 := .add (.const rT235.y2) (.neg (.const rT235.y1))) (e2 := .const ⟨35, 2, by decide⟩) fun _ => by
      simp only [RE.ev]; decide)
    (R.le_of_eqv (ofQ_mulE _ _)) (abs_self_sub rT235.y2)
    (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const rT235.y1) (.neg (.const rT235.y2))) (e2 := .const ⟨-35, 2, by decide⟩)
      fun _ => by simp only [RE.ev]; decide)) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
    (by decide) (theta235 rT235_bd (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)
    piHalf_le_cert pi_ge_cert (sumHT2_lo Ls) (by decide +kernel) (Q.le_refl _)

/-! ## The exact count and the Riemann hypothesis up to height `200` -/

/-- Turing's whole rectangle `[−95/2, 48] × [−100, 100]` (the box below `rT235`). -/
abbrev rW200 : Rct := rLow rT235 (by decide : Q.Lt 0 rT235.y1)

theorem rW200_bd : rW200.Bd 118 := rLow_bd rT235_bd _

local notation "cT2" => cXW 0 (4 ^ 48 - 1) (GLA (118 + 118)) 3

/-- The boundary lower bound of `ξ` on `rW₂₀₀` (`xi_low_wide`, as in `turing_235`). -/
theorem lowW200 : BdLowF rW200 Xi cT2 :=
  (xi_low_wide rT235_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre100 zre1175).2.1

/-- `rW₂₀₀` lies in the disc `‖z − 1/4‖ ≤ 591/4`. -/
theorem hinW2 : ∀ z, rW200.In z → R.Le (norm (z + -ctr (invSucc 3) 0)) (R.ofQ (mq (590 + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (R.add_le_add (abs_le_half_width (c := invSucc 3) (e := ⟨191, 4, by decide⟩)
    (R.le_trans (R.ofQ_le (by decide)) hz.1.1) (R.le_trans hz.1.2 (R.ofQ_le (by decide))))
    (abs_le_half_width (c := 0) (e := 100) (R.le_trans (R.ofQ_le (by decide)) hz.2.1) (R.le_trans hz.2.2 (R.ofQ_le (by decide)))))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

/-- The `158` zeros of W584 as located zeros of `rW₂₀₀`. -/
def zsW2 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) (i : Nat) : ZPt rW200 118 :=
  (zs200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i).widen (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The exact count at height `200` by Turing's method**: the zero count of `ξ` on `[−95/2, 48] × [−100, 100]` is
  `2πi·158` — `≤ 158` by `turing_235`, `≥ 158` by the zeros of W584 (`wind_ge`). -/
theorem count_exact_W200 : Eqv (xiCount rW200_bd cT2) (c2pi * ofR (R.ofQ (ofInt 158))) := by
  obtain ⟨N, hN, hle⟩ := turing_235
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨⟨γ30, h301, h302, h300⟩, ⟨γ31, h311, h312, h310⟩, ⟨γ32, h321, h322, h320⟩, ⟨γ33, h331, h332, h330⟩, ⟨γ34, h341, h342, h340⟩, ⟨γ35, h351, h352, h350⟩, ⟨γ36, h361, h362, h360⟩, ⟨γ37, h371, h372, h370⟩, ⟨γ38, h381, h382, h380⟩, ⟨γ39, h391, h392, h390⟩, ⟨γ40, h401, h402, h400⟩, ⟨γ41, h411, h412, h410⟩, ⟨γ42, h421, h422, h420⟩, ⟨γ43, h431, h432, h430⟩, ⟨γ44, h441, h442, h440⟩, ⟨γ45, h451, h452, h450⟩, ⟨γ46, h461, h462, h460⟩, ⟨γ47, h471, h472, h470⟩, ⟨γ48, h481, h482, h480⟩, ⟨γ49, h491, h492, h490⟩, ⟨γ50, h501, h502, h500⟩, ⟨γ51, h511, h512, h510⟩, ⟨γ52, h521, h522, h520⟩, ⟨γ53, h531, h532, h530⟩, ⟨γ54, h541, h542, h540⟩, ⟨γ55, h551, h552, h550⟩, ⟨γ56, h561, h562, h560⟩, ⟨γ57, h571, h572, h570⟩, ⟨γ58, h581, h582, h580⟩, ⟨γ59, h591, h592, h590⟩, ⟨γ60, h601, h602, h600⟩, ⟨γ61, h611, h612, h610⟩, ⟨γ62, h621, h622, h620⟩, ⟨γ63, h631, h632, h630⟩, ⟨γ64, h641, h642, h640⟩, ⟨γ65, h651, h652, h650⟩, ⟨γ66, h661, h662, h660⟩, ⟨γ67, h671, h672, h670⟩, ⟨γ68, h681, h682, h680⟩, ⟨γ69, h691, h692, h690⟩, ⟨γ70, h701, h702, h700⟩, ⟨γ71, h711, h712, h710⟩, ⟨γ72, h721, h722, h720⟩, ⟨γ73, h731, h732, h730⟩, ⟨γ74, h741, h742, h740⟩, ⟨γ75, h751, h752, h750⟩, ⟨γ76, h761, h762, h760⟩, ⟨γ77, h771, h772, h770⟩, ⟨γ78, h781, h782, h780⟩, ⟨γ79, h791, h792, h790⟩⟩ := zeros_new_200
  obtain ⟨m, hm, hw⟩ := wind_ge rW200_bd (by decide) hinW2 158 (xiHolo rW200_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zsW2 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ ⟨γ30, h301, h302, h300⟩ ⟨γ31, h311, h312, h310⟩ ⟨γ32, h321, h322, h320⟩ ⟨γ33, h331, h332, h330⟩ ⟨γ34, h341, h342, h340⟩ ⟨γ35, h351, h352, h350⟩ ⟨γ36, h361, h362, h360⟩ ⟨γ37, h371, h372, h370⟩ ⟨γ38, h381, h382, h380⟩ ⟨γ39, h391, h392, h390⟩ ⟨γ40, h401, h402, h400⟩ ⟨γ41, h411, h412, h410⟩ ⟨γ42, h421, h422, h420⟩ ⟨γ43, h431, h432, h430⟩ ⟨γ44, h441, h442, h440⟩ ⟨γ45, h451, h452, h450⟩ ⟨γ46, h461, h462, h460⟩ ⟨γ47, h471, h472, h470⟩ ⟨γ48, h481, h482, h480⟩ ⟨γ49, h491, h492, h490⟩ ⟨γ50, h501, h502, h500⟩ ⟨γ51, h511, h512, h510⟩ ⟨γ52, h521, h522, h520⟩ ⟨γ53, h531, h532, h530⟩ ⟨γ54, h541, h542, h540⟩ ⟨γ55, h551, h552, h550⟩ ⟨γ56, h561, h562, h560⟩ ⟨γ57, h571, h572, h570⟩ ⟨γ58, h581, h582, h580⟩ ⟨γ59, h591, h592, h590⟩ ⟨γ60, h601, h602, h600⟩ ⟨γ61, h611, h612, h610⟩ ⟨γ62, h621, h622, h620⟩ ⟨γ63, h631, h632, h630⟩ ⟨γ64, h641, h642, h640⟩ ⟨γ65, h651, h652, h650⟩ ⟨γ66, h661, h662, h660⟩ ⟨γ67, h671, h672, h670⟩ ⟨γ68, h681, h682, h680⟩ ⟨γ69, h691, h692, h690⟩ ⟨γ70, h701, h702, h700⟩ ⟨γ71, h711, h712, h710⟩ ⟨γ72, h721, h722, h720⟩ ⟨γ73, h731, h732, h730⟩ ⟨γ74, h741, h742, h740⟩ ⟨γ75, h751, h752, h750⟩ ⟨γ76, h761, h762, h760⟩ ⟨γ77, h771, h772, h770⟩ ⟨γ78, h781, h782, h780⟩ ⟨γ79, h791, h792, h790⟩)
    (h0s200 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ ⟨γ30, h301, h302, h300⟩ ⟨γ31, h311, h312, h310⟩ ⟨γ32, h321, h322, h320⟩ ⟨γ33, h331, h332, h330⟩ ⟨γ34, h341, h342, h340⟩ ⟨γ35, h351, h352, h350⟩ ⟨γ36, h361, h362, h360⟩ ⟨γ37, h371, h372, h370⟩ ⟨γ38, h381, h382, h380⟩ ⟨γ39, h391, h392, h390⟩ ⟨γ40, h401, h402, h400⟩ ⟨γ41, h411, h412, h410⟩ ⟨γ42, h421, h422, h420⟩ ⟨γ43, h431, h432, h430⟩ ⟨γ44, h441, h442, h440⟩ ⟨γ45, h451, h452, h450⟩ ⟨γ46, h461, h462, h460⟩ ⟨γ47, h471, h472, h470⟩ ⟨γ48, h481, h482, h480⟩ ⟨γ49, h491, h492, h490⟩ ⟨γ50, h501, h502, h500⟩ ⟨γ51, h511, h512, h510⟩ ⟨γ52, h521, h522, h520⟩ ⟨γ53, h531, h532, h530⟩ ⟨γ54, h541, h542, h540⟩ ⟨γ55, h551, h552, h550⟩ ⟨γ56, h561, h562, h560⟩ ⟨γ57, h571, h572, h570⟩ ⟨γ58, h581, h582, h580⟩ ⟨γ59, h591, h592, h590⟩ ⟨γ60, h601, h602, h600⟩ ⟨γ61, h611, h612, h610⟩ ⟨γ62, h621, h622, h620⟩ ⟨γ63, h631, h632, h630⟩ ⟨γ64, h641, h642, h640⟩ ⟨γ65, h651, h652, h650⟩ ⟨γ66, h661, h662, h660⟩ ⟨γ67, h671, h672, h670⟩ ⟨γ68, h681, h682, h680⟩ ⟨γ69, h691, h692, h690⟩ ⟨γ70, h701, h702, h700⟩ ⟨γ71, h711, h712, h710⟩ ⟨γ72, h721, h722, h720⟩ ⟨γ73, h731, h732, h730⟩ ⟨γ74, h741, h742, h740⟩ ⟨γ75, h751, h752, h750⟩ ⟨γ76, h761, h762, h760⟩ ⟨γ77, h771, h772, h770⟩ ⟨γ78, h781, h782, h780⟩ ⟨γ79, h791, h792, h790⟩) (hap200 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ ⟨γ30, h301, h302, h300⟩ ⟨γ31, h311, h312, h310⟩ ⟨γ32, h321, h322, h320⟩ ⟨γ33, h331, h332, h330⟩ ⟨γ34, h341, h342, h340⟩ ⟨γ35, h351, h352, h350⟩ ⟨γ36, h361, h362, h360⟩ ⟨γ37, h371, h372, h370⟩ ⟨γ38, h381, h382, h380⟩ ⟨γ39, h391, h392, h390⟩ ⟨γ40, h401, h402, h400⟩ ⟨γ41, h411, h412, h410⟩ ⟨γ42, h421, h422, h420⟩ ⟨γ43, h431, h432, h430⟩ ⟨γ44, h441, h442, h440⟩ ⟨γ45, h451, h452, h450⟩ ⟨γ46, h461, h462, h460⟩ ⟨γ47, h471, h472, h470⟩ ⟨γ48, h481, h482, h480⟩ ⟨γ49, h491, h492, h490⟩ ⟨γ50, h501, h502, h500⟩ ⟨γ51, h511, h512, h510⟩ ⟨γ52, h521, h522, h520⟩ ⟨γ53, h531, h532, h530⟩ ⟨γ54, h541, h542, h540⟩ ⟨γ55, h551, h552, h550⟩ ⟨γ56, h561, h562, h560⟩ ⟨γ57, h571, h572, h570⟩ ⟨γ58, h581, h582, h580⟩ ⟨γ59, h591, h592, h590⟩ ⟨γ60, h601, h602, h600⟩ ⟨γ61, h611, h612, h610⟩ ⟨γ62, h621, h622, h620⟩ ⟨γ63, h631, h632, h630⟩ ⟨γ64, h641, h642, h640⟩ ⟨γ65, h651, h652, h650⟩ ⟨γ66, h661, h662, h660⟩ ⟨γ67, h671, h672, h670⟩ ⟨γ68, h681, h682, h680⟩ ⟨γ69, h691, h692, h690⟩ ⟨γ70, h701, h702, h700⟩ ⟨γ71, h711, h712, h710⟩ ⟨γ72, h721, h722, h720⟩ ⟨γ73, h731, h732, h730⟩ ⟨γ74, h741, h742, h740⟩ ⟨γ75, h751, h752, h750⟩ ⟨γ76, h761, h762, h760⟩ ⟨γ77, h771, h772, h770⟩ ⟨γ78, h781, h782, h780⟩ ⟨γ79, h791, h792, h790⟩) lowW200
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt N))) := eqv_trans (eqv_symm hw) hN
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  have hN158 : N = 158 := by omega
  subst hN158
  exact hN

def zsW2b (zs : Nat → ZPt rW200 118) (p : ZPt rW200 118) (i : Nat) : ZPt rW200 118 := if i = 158 then p else zs i

theorem zsW2b_last (zs : Nat → ZPt rW200 118) (p : ZPt rW200 118) : zsW2b zs p 158 = p := by simp [zsW2b]
theorem zsW2b_lt (zs : Nat → ZPt rW200 118) (p : ZPt rW200 118) {i : Nat} (h : i < 158) : zsW2b zs p i = zs i := by
  simp [zsW2b, Nat.ne_of_lt h]

theorem no_extra_zeroW2 (L1 : LZ t14 t15) (L2 : LZ t21 t22) (L3 : LZ t25 t26) (L4 : LZ t30 t31) (L5 : LZ t32 t33) (L6 : LZ t37 t38) (L7 : LZ t40 t41) (L8 : LZ t43 t44) (L9 : LZ t47 t485) (L10 : LZ t49 t50) (L11 : LZ t52 t535) (L12 : LZ t555 t57) (L13 : LZ t585 t60) (L14 : LZ t605 t615) (L15 : LZ t645 t66) (L16 : LZ t665 t68) (L17 : LZ t69 t705) (L18 : LZ t715 t73) (L19 : LZ t75 t765) (L20 : LZ t77 t78) (L21 : LZ t785 t80) (L22 : LZ t825 t84) (L23 : LZ t845 t855) (L24 : LZ t87 t88) (L25 : LZ t885 t895) (L26 : LZ t92 t935) (L27 : LZ t94 t95) (L28 : LZ t955 t965) (L29 : LZ t98 t995) (L30 : LZ t101 t1015) (L31 : LZ t1035 t104) (L32 : LZ t10525 t10575) (L33 : LZ t107 t1075) (L34 : LZ t11075 t11125) (L35 : LZ t11175 t11225) (L36 : LZ t114 t1145) (L37 : LZ t116 t1165) (L38 : LZ t1185 t119) (L39 : LZ t121 t1215) (L40 : LZ t12275 t12325) (L41 : LZ t124 t1245) (L42 : LZ t12725 t12775) (L43 : LZ t1295 t130) (L44 : LZ t131 t1315) (L45 : LZ t13325 t13375) (L46 : LZ t1345 t135) (L47 : LZ t138 t1385) (L48 : LZ t1395 t140) (L49 : LZ t141 t1415) (L50 : LZ t143 t1435) (L51 : LZ t14575 t14625) (L52 : LZ t147 t1475) (L53 : LZ t14975 t15025) (L54 : LZ t15075 t15125) (L55 : LZ t15275 t15325) (L56 : LZ t156 t1565) (L57 : LZ t1575 t158) (L58 : LZ t1585 t159) (L59 : LZ t161 t1615) (L60 : LZ t163 t1635) (L61 : LZ t1655 t166) (L62 : LZ t167 t1675) (L63 : LZ t16875 t16925) (L64 : LZ t16975 t17025) (L65 : LZ t173 t1735) (L66 : LZ t1745 t175) (L67 : LZ t176 t1765) (L68 : LZ t178 t1785) (L69 : LZ t1795 t180) (L70 : LZ t182 t1825) (L71 : LZ t1845 t185) (L72 : LZ t1855 t186) (L73 : LZ t187 t1875) (L74 : LZ t18925 t18975) (L75 : LZ t19175 t19225) (L76 : LZ t19275 t1935) (L77 : LZ t195 t19575) (L78 : LZ t1965 t19725) (L79 : LZ t19775 t19825) {w : Cx} (hw : rW200.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo rW200_bd) lowW200 hw h0
  have h0s : ∀ i, i < 159 → Eqv (Xi (zsW2b (zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin rW200_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 158
    · subst h; rw [zsW2b_last]; exact h0
    · rw [zsW2b_lt _ _ (by omega)]; exact h0s200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i (by omega)
  have hre' : ∀ j, j < 158 → R.Le (R.ofQ (invSucc (A' + 3))) (norm (w + -(zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z)) := fun j hj => by
    have e : (zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z.re = R.ofQ (invSucc 3) := re200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 159 → j < 159 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 3))) (norm ((zsW2b (zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin rW200_bd hw hmar) i).z +
        -(zsW2b (zsW2 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79) (ZPt.ofMargin rW200_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 158
    · subst h1; rw [zsW2b_last, zsW2b_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 158
      · subst h2; rw [zsW2b_last, zsW2b_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zsW2b_lt _ _ (by omega), zsW2b_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hap200 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16 L17 L18 L19 L20 L21 L22 L23 L24 L25 L26 L27 L28 L29 L30 L31 L32 L33 L34 L35 L36 L37 L38 L39 L40 L41 L42 L43 L44 L45 L46 L47 L48 L49 L50 L51 L52 L53 L54 L55 L56 L57 L58 L59 L60 L61 L62 L63 L64 L65 L66 L67 L68 L69 L70 L71 L72 L73 L74 L75 L76 L77 L78 L79 i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 159 590 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge rW200_bd (by decide) hinW2 159 (xiHolo rW200_bd) hB _ h0s hap lowW200
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 158))) := eqv_trans (eqv_symm hwind) count_exact_W200
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega


/-- **The Riemann hypothesis on Turing's rectangle up to height `200`**: every zero `w` of `ξ` in
  `[−95/2, 48] × [−100, 100]` (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 200`) has `Re w = 1/4`, by Turing's count
  (`count_exact_W200`). -/
theorem rh_upto_200T {w : Cx} (hw : rW200.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨⟨γ30, h301, h302, h300⟩, ⟨γ31, h311, h312, h310⟩, ⟨γ32, h321, h322, h320⟩, ⟨γ33, h331, h332, h330⟩, ⟨γ34, h341, h342, h340⟩, ⟨γ35, h351, h352, h350⟩, ⟨γ36, h361, h362, h360⟩, ⟨γ37, h371, h372, h370⟩, ⟨γ38, h381, h382, h380⟩, ⟨γ39, h391, h392, h390⟩, ⟨γ40, h401, h402, h400⟩, ⟨γ41, h411, h412, h410⟩, ⟨γ42, h421, h422, h420⟩, ⟨γ43, h431, h432, h430⟩, ⟨γ44, h441, h442, h440⟩, ⟨γ45, h451, h452, h450⟩, ⟨γ46, h461, h462, h460⟩, ⟨γ47, h471, h472, h470⟩, ⟨γ48, h481, h482, h480⟩, ⟨γ49, h491, h492, h490⟩, ⟨γ50, h501, h502, h500⟩, ⟨γ51, h511, h512, h510⟩, ⟨γ52, h521, h522, h520⟩, ⟨γ53, h531, h532, h530⟩, ⟨γ54, h541, h542, h540⟩, ⟨γ55, h551, h552, h550⟩, ⟨γ56, h561, h562, h560⟩, ⟨γ57, h571, h572, h570⟩, ⟨γ58, h581, h582, h580⟩, ⟨γ59, h591, h592, h590⟩, ⟨γ60, h601, h602, h600⟩, ⟨γ61, h611, h612, h610⟩, ⟨γ62, h621, h622, h620⟩, ⟨γ63, h631, h632, h630⟩, ⟨γ64, h641, h642, h640⟩, ⟨γ65, h651, h652, h650⟩, ⟨γ66, h661, h662, h660⟩, ⟨γ67, h671, h672, h670⟩, ⟨γ68, h681, h682, h680⟩, ⟨γ69, h691, h692, h690⟩, ⟨γ70, h701, h702, h700⟩, ⟨γ71, h711, h712, h710⟩, ⟨γ72, h721, h722, h720⟩, ⟨γ73, h731, h732, h730⟩, ⟨γ74, h741, h742, h740⟩, ⟨γ75, h751, h752, h750⟩, ⟨γ76, h761, h762, h760⟩, ⟨γ77, h771, h772, h770⟩, ⟨γ78, h781, h782, h780⟩, ⟨γ79, h791, h792, h790⟩⟩ := zeros_new_200
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 1) (Y := R.ofQ 0) fun k => ?_)
  have hq := abs_seq_le w.re (4 * k + 3)
  have eq1 : R.Eqv (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -R.ofQ (invSucc 3))) (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3))) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)) (R.abs_ofQ_eqv _)
  cases (inferInstance : Decidable (Q.Le (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)) (invSucc (2 * k + 1)))) with
  | isTrue h =>
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun v => by qringc)))
      (R.le_trans (R.abs_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) hq) (R.le_of_eqv_of_le eq1 (R.ofQ_le h))) ?_
    exact R.le_of_le_of_eqv (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (q_rou k))) (R.eqv_trans (R.ofQ_eqv (q_small_one k)) (R.eqv_symm R.ofQ_add))
  | isFalse h =>
    exfalso
    have hlt := Q.lt_of_not_le h
    have T : R.Le (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)))
        (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -w.re) + R.abs (w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm eq1)) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
        (e1 := .add (.var 1) (.neg (.var 2))) (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 0) (.neg (.var 2)))) fun v => by qringc)))
        (R.abs_add_le _ _))
    refine no_extra_zeroW2 ⟨γ1, h11, h12, h10⟩ ⟨γ2, h21, h22, h20⟩ ⟨γ3, h31, h32, h30⟩ ⟨γ4, h41, h42, h40⟩ ⟨γ5, h51, h52, h50⟩ ⟨γ6, h61, h62, h60⟩ ⟨γ7, h71, h72, h70⟩ ⟨γ8, h81, h82, h80⟩ ⟨γ9, h91, h92, h90⟩ ⟨γ10, h101, h102, h100⟩ ⟨γ11, h111, h112, h110⟩ ⟨γ12, h121, h122, h120⟩ ⟨γ13, h131, h132, h130⟩ ⟨γ14, h141, h142, h140⟩ ⟨γ15, h151, h152, h150⟩ ⟨γ16, h161, h162, h160⟩ ⟨γ17, h171, h172, h170⟩ ⟨γ18, h181, h182, h180⟩ ⟨γ19, h191, h192, h190⟩ ⟨γ20, h201, h202, h200⟩ ⟨γ21, h211, h212, h210⟩ ⟨γ22, h221, h222, h220⟩ ⟨γ23, h231, h232, h230⟩ ⟨γ24, h241, h242, h240⟩ ⟨γ25, h251, h252, h250⟩ ⟨γ26, h261, h262, h260⟩ ⟨γ27, h271, h272, h270⟩ ⟨γ28, h281, h282, h280⟩ ⟨γ29, h291, h292, h290⟩ ⟨γ30, h301, h302, h300⟩ ⟨γ31, h311, h312, h310⟩ ⟨γ32, h321, h322, h320⟩ ⟨γ33, h331, h332, h330⟩ ⟨γ34, h341, h342, h340⟩ ⟨γ35, h351, h352, h350⟩ ⟨γ36, h361, h362, h360⟩ ⟨γ37, h371, h372, h370⟩ ⟨γ38, h381, h382, h380⟩ ⟨γ39, h391, h392, h390⟩ ⟨γ40, h401, h402, h400⟩ ⟨γ41, h411, h412, h410⟩ ⟨γ42, h421, h422, h420⟩ ⟨γ43, h431, h432, h430⟩ ⟨γ44, h441, h442, h440⟩ ⟨γ45, h451, h452, h450⟩ ⟨γ46, h461, h462, h460⟩ ⟨γ47, h471, h472, h470⟩ ⟨γ48, h481, h482, h480⟩ ⟨γ49, h491, h492, h490⟩ ⟨γ50, h501, h502, h500⟩ ⟨γ51, h511, h512, h510⟩ ⟨γ52, h521, h522, h520⟩ ⟨γ53, h531, h532, h530⟩ ⟨γ54, h541, h542, h540⟩ ⟨γ55, h551, h552, h550⟩ ⟨γ56, h561, h562, h560⟩ ⟨γ57, h571, h572, h570⟩ ⟨γ58, h581, h582, h580⟩ ⟨γ59, h591, h592, h590⟩ ⟨γ60, h601, h602, h600⟩ ⟨γ61, h611, h612, h610⟩ ⟨γ62, h621, h622, h620⟩ ⟨γ63, h631, h632, h630⟩ ⟨γ64, h641, h642, h640⟩ ⟨γ65, h651, h652, h650⟩ ⟨γ66, h661, h662, h660⟩ ⟨γ67, h671, h672, h670⟩ ⟨γ68, h681, h682, h680⟩ ⟨γ69, h691, h692, h690⟩ ⟨γ70, h701, h702, h700⟩ ⟨γ71, h711, h712, h710⟩ ⟨γ72, h721, h722, h720⟩ ⟨γ73, h731, h732, h730⟩ ⟨γ74, h741, h742, h740⟩ ⟨γ75, h751, h752, h750⟩ ⟨γ76, h761, h762, h760⟩ ⟨γ77, h771, h772, h770⟩ ⟨γ78, h781, h782, h780⟩ ⟨γ79, h791, h792, h790⟩ hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

end Cx

end TDLean.Constructive
