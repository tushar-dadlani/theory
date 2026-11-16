/-
  TDLean.PureReal.CRH308308 -- **H298: the exact zero count of `ξ` up to height `308`, and the Riemann hypothesis up to
  height `308`, with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308`): Turing's bound
  `turing_344` (Turing's method at `308` and `344`, from `turing_certify_wideF` with the side and far bounds, the twenty-two window zeros `zsT3`, `theta344`, `hnz_of` and `crit_closeG`; proved here) and the 143 located zeros below `308` with their conjugates (`lzsW3`, from the zero lists
  to height 50, 100, 200, 235 and the Riemann–Siegel certificates to 308), pairwise `1/8` apart (`hapW3`,
  `CRH308Key308`), give **`count_exact_W308`**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is `2πi·286`, and
  **`rh_upto_308T`**: every zero of `ξ` there has `Re w = 1/4` (the zeros of `ζ` with `|Im s| ≤ 308`, `−95 ≤ Re s ≤ 96`
  lie on the critical line). As a Dedekind cut: **`theta308_cut`**, the supremum of the real parts of
  the zeros in the box is exactly `1/2` (follow-up 6e (b)). RH itself stays open.

  Built under a 10.5 GB address cap (owner's exception for this one module; its imports need more than 9 GB of address space). Resident memory stays under 8 GB.
  Guards: `TDLean/Audit/PureRealWave345.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRHPrep308
import TDLean.PureReal.CTheta344308
import TDLean.PureReal.CZeroT344308
import TDLean.PureReal.CRH308T308
import TDLean.PureReal.CCritClose308
import TDLean.PureReal.CTuringFarN308
import TDLean.PureReal.CFar308
import TDLean.PureReal.CFar344
import TDLean.PureReal.CSide308
import TDLean.PureReal.CSide344
import TDLean.PureReal.CRH308Key308
import TDLean.PureReal.CZeroList100308
import TDLean.PureReal.CZeroList200308
import TDLean.PureReal.CZeroList235308
import TDLean.PureReal.CZeroList308308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C


set_option maxRecDepth 20000

local notation "cT3" => cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3

/-- **Turing's method at heights `308` and `344`**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is at most
  `286`. -/
theorem turing_344 : ∃ N : Z, Eqv (xiCount (rLow_bd rT344_bd (by decide : Q.Lt 0 rT344.y1))
    (cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3)) (c2pi * ofR (R.ofQ (Q.ofZ N))) ∧ Z.Le N 286 := by
  obtain ⟨Ls⟩ := lzsT3
  have hlow := (xi_low_wide rT344_bd (by decide) (by decide) (by decide) (N := 48) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (e := 3) (Nat.le_refl _) zre154 zre172).1
  obtain ⟨nt, hnz⟩ := hnz_of rT344_bd (by decide) hlow (B0 := 163) (by decide) (by decide) hinT3
  refine turing_certify_wideF hh1_308 hhH_308 (zseg_low_of hh1_308 hhH_308 zsegHalf308) side308
    hh1_344 hhH_344 (zseg_low_of hh1_344 hhH_344 zsegHalf344) side344
    rT344_bd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (k := 0) (by decide) (by decide) (Nx := 48) (e := 3) (by decide) (by decide) (by decide) (Nat.le_refl _) zre154 zre172
    (by decide) (by decide) (by decide) (n := 94) (by decide) (by decide) (Ba := 1) (Bb := 173) (by decide) (by decide) hcT3
    (K := 48) (by decide) (by decide) (kG := 0) (eG := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Bb2 := 96) (by decide) (by decide) (far308 (by decide) (by decide)) (far344 (by decide) (by decide))
    (by decide) (by decide) (B0 := 163) (by decide) (by decide) hinT3 22 (bigSq_bd (B0 := 163) (by decide) (by decide) _)
    (zsT3 Ls) (h0sT3 Ls) (A := 7) (hapT3 Ls) hnz 286 ?_
  refine crit_closeG (d := (18 : Q)) (u := Q.ofZ (286 + 1) * ((18 : Q) * (qpiL + qpiL))) (by decide) (by decide) (by decide)
    (RE.eqvQ [] (e1 := .add (.const rT344.y2) (.neg (.const rT344.y1))) (e2 := .const (18 : Q)) (by decide +kernel))
    (R.le_of_eqv (R.ofQ_mulE _ _)) (abs_self_sub rT344.y2)
    (R.eqv_trans (R.abs_respects (RE.eqvQ [] (e1 := .add (.const rT344.y1) (.neg (.const rT344.y2))) (e2 := .const (-(Q.frac (Z.ofNat 18) 0)))
      (by decide +kernel))) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
    (by decide) (theta344 rT344_bd (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl)
    piHalf_le_cert pi_ge_cert (sumHT3_lo Ls) (by decide +kernel) (Q.le_refl _)


/-! ## The exact count and RH to height 308 -/




/-- **The 143 zeros below `308` exist** as a family of located zeros. -/
theorem lzsW3 : Nonempty (∀ i, i < 143 → LZ (azW i) (bzW i)) := by
  obtain ⟨⟨γ1, h11, h12, h10⟩, ⟨γ2, h21, h22, h20⟩, ⟨γ3, h31, h32, h30⟩, ⟨γ4, h41, h42, h40⟩, ⟨γ5, h51, h52, h50⟩,
    ⟨γ6, h61, h62, h60⟩, ⟨γ7, h71, h72, h70⟩, ⟨γ8, h81, h82, h80⟩, ⟨γ9, h91, h92, h90⟩, ⟨γ10, h101, h102, h100⟩⟩ := ten_zeros_50
  obtain ⟨⟨γ11, h111, h112, h110⟩, ⟨γ12, h121, h122, h120⟩, ⟨γ13, h131, h132, h130⟩, ⟨γ14, h141, h142, h140⟩, ⟨γ15, h151, h152, h150⟩, ⟨γ16, h161, h162, h160⟩, ⟨γ17, h171, h172, h170⟩, ⟨γ18, h181, h182, h180⟩, ⟨γ19, h191, h192, h190⟩, ⟨γ20, h201, h202, h200⟩, ⟨γ21, h211, h212, h210⟩, ⟨γ22, h221, h222, h220⟩, ⟨γ23, h231, h232, h230⟩, ⟨γ24, h241, h242, h240⟩, ⟨γ25, h251, h252, h250⟩, ⟨γ26, h261, h262, h260⟩, ⟨γ27, h271, h272, h270⟩, ⟨γ28, h281, h282, h280⟩, ⟨γ29, h291, h292, h290⟩⟩ := zeros_new_100
  obtain ⟨⟨γ30, h301, h302, h300⟩, ⟨γ31, h311, h312, h310⟩, ⟨γ32, h321, h322, h320⟩, ⟨γ33, h331, h332, h330⟩, ⟨γ34, h341, h342, h340⟩, ⟨γ35, h351, h352, h350⟩, ⟨γ36, h361, h362, h360⟩, ⟨γ37, h371, h372, h370⟩, ⟨γ38, h381, h382, h380⟩, ⟨γ39, h391, h392, h390⟩, ⟨γ40, h401, h402, h400⟩, ⟨γ41, h411, h412, h410⟩, ⟨γ42, h421, h422, h420⟩, ⟨γ43, h431, h432, h430⟩, ⟨γ44, h441, h442, h440⟩, ⟨γ45, h451, h452, h450⟩, ⟨γ46, h461, h462, h460⟩, ⟨γ47, h471, h472, h470⟩, ⟨γ48, h481, h482, h480⟩, ⟨γ49, h491, h492, h490⟩, ⟨γ50, h501, h502, h500⟩, ⟨γ51, h511, h512, h510⟩, ⟨γ52, h521, h522, h520⟩, ⟨γ53, h531, h532, h530⟩, ⟨γ54, h541, h542, h540⟩, ⟨γ55, h551, h552, h550⟩, ⟨γ56, h561, h562, h560⟩, ⟨γ57, h571, h572, h570⟩, ⟨γ58, h581, h582, h580⟩, ⟨γ59, h591, h592, h590⟩, ⟨γ60, h601, h602, h600⟩, ⟨γ61, h611, h612, h610⟩, ⟨γ62, h621, h622, h620⟩, ⟨γ63, h631, h632, h630⟩, ⟨γ64, h641, h642, h640⟩, ⟨γ65, h651, h652, h650⟩, ⟨γ66, h661, h662, h660⟩, ⟨γ67, h671, h672, h670⟩, ⟨γ68, h681, h682, h680⟩, ⟨γ69, h691, h692, h690⟩, ⟨γ70, h701, h702, h700⟩, ⟨γ71, h711, h712, h710⟩, ⟨γ72, h721, h722, h720⟩, ⟨γ73, h731, h732, h730⟩, ⟨γ74, h741, h742, h740⟩, ⟨γ75, h751, h752, h750⟩, ⟨γ76, h761, h762, h760⟩, ⟨γ77, h771, h772, h770⟩, ⟨γ78, h781, h782, h780⟩, ⟨γ79, h791, h792, h790⟩⟩ := zeros_new_200
  obtain ⟨⟨γ80, h801, h802, h800⟩, ⟨γ81, h811, h812, h810⟩, ⟨γ82, h821, h822, h820⟩, ⟨γ83, h831, h832, h830⟩, ⟨γ84, h841, h842, h840⟩, ⟨γ85, h851, h852, h850⟩, ⟨γ86, h861, h862, h860⟩, ⟨γ87, h871, h872, h870⟩, ⟨γ88, h881, h882, h880⟩, ⟨γ89, h891, h892, h890⟩, ⟨γ90, h901, h902, h900⟩, ⟨γ91, h911, h912, h910⟩, ⟨γ92, h921, h922, h920⟩, ⟨γ93, h931, h932, h930⟩, ⟨γ94, h941, h942, h940⟩, ⟨γ95, h951, h952, h950⟩, ⟨γ96, h961, h962, h960⟩, ⟨γ97, h971, h972, h970⟩, ⟨γ98, h981, h982, h980⟩, ⟨γ99, h991, h992, h990⟩⟩ := zeros_new_235
  obtain ⟨⟨γ100, h1001, h1002, h1000⟩, ⟨γ101, h1011, h1012, h1010⟩, ⟨γ102, h1021, h1022, h1020⟩, ⟨γ103, h1031, h1032, h1030⟩, ⟨γ104, h1041, h1042, h1040⟩, ⟨γ105, h1051, h1052, h1050⟩, ⟨γ106, h1061, h1062, h1060⟩, ⟨γ107, h1071, h1072, h1070⟩, ⟨γ108, h1081, h1082, h1080⟩, ⟨γ109, h1091, h1092, h1090⟩, ⟨γ110, h1101, h1102, h1100⟩, ⟨γ111, h1111, h1112, h1110⟩, ⟨γ112, h1121, h1122, h1120⟩, ⟨γ113, h1131, h1132, h1130⟩, ⟨γ114, h1141, h1142, h1140⟩, ⟨γ115, h1151, h1152, h1150⟩, ⟨γ116, h1161, h1162, h1160⟩, ⟨γ117, h1171, h1172, h1170⟩, ⟨γ118, h1181, h1182, h1180⟩, ⟨γ119, h1191, h1192, h1190⟩, ⟨γ120, h1201, h1202, h1200⟩, ⟨γ121, h1211, h1212, h1210⟩, ⟨γ122, h1221, h1222, h1220⟩, ⟨γ123, h1231, h1232, h1230⟩, ⟨γ124, h1241, h1242, h1240⟩, ⟨γ125, h1251, h1252, h1250⟩, ⟨γ126, h1261, h1262, h1260⟩, ⟨γ127, h1271, h1272, h1270⟩, ⟨γ128, h1281, h1282, h1280⟩, ⟨γ129, h1291, h1292, h1290⟩, ⟨γ130, h1301, h1302, h1300⟩, ⟨γ131, h1311, h1312, h1310⟩, ⟨γ132, h1321, h1322, h1320⟩, ⟨γ133, h1331, h1332, h1330⟩, ⟨γ134, h1341, h1342, h1340⟩, ⟨γ135, h1351, h1352, h1350⟩, ⟨γ136, h1361, h1362, h1360⟩, ⟨γ137, h1371, h1372, h1370⟩, ⟨γ138, h1381, h1382, h1380⟩, ⟨γ139, h1391, h1392, h1390⟩, ⟨γ140, h1401, h1402, h1400⟩, ⟨γ141, h1411, h1412, h1410⟩, ⟨γ142, h1421, h1422, h1420⟩, ⟨γ143, h1431, h1432, h1430⟩⟩ := zeros_new_308
  exact ⟨fun i hi => match i, hi with
    | 0, _ => ⟨γ1, h11, h12, h10⟩
    | 1, _ => ⟨γ2, h21, h22, h20⟩
    | 2, _ => ⟨γ3, h31, h32, h30⟩
    | 3, _ => ⟨γ4, h41, h42, h40⟩
    | 4, _ => ⟨γ5, h51, h52, h50⟩
    | 5, _ => ⟨γ6, h61, h62, h60⟩
    | 6, _ => ⟨γ7, h71, h72, h70⟩
    | 7, _ => ⟨γ8, h81, h82, h80⟩
    | 8, _ => ⟨γ9, h91, h92, h90⟩
    | 9, _ => ⟨γ10, h101, h102, h100⟩
    | 10, _ => ⟨γ11, h111, h112, h110⟩
    | 11, _ => ⟨γ12, h121, h122, h120⟩
    | 12, _ => ⟨γ13, h131, h132, h130⟩
    | 13, _ => ⟨γ14, h141, h142, h140⟩
    | 14, _ => ⟨γ15, h151, h152, h150⟩
    | 15, _ => ⟨γ16, h161, h162, h160⟩
    | 16, _ => ⟨γ17, h171, h172, h170⟩
    | 17, _ => ⟨γ18, h181, h182, h180⟩
    | 18, _ => ⟨γ19, h191, h192, h190⟩
    | 19, _ => ⟨γ20, h201, h202, h200⟩
    | 20, _ => ⟨γ21, h211, h212, h210⟩
    | 21, _ => ⟨γ22, h221, h222, h220⟩
    | 22, _ => ⟨γ23, h231, h232, h230⟩
    | 23, _ => ⟨γ24, h241, h242, h240⟩
    | 24, _ => ⟨γ25, h251, h252, h250⟩
    | 25, _ => ⟨γ26, h261, h262, h260⟩
    | 26, _ => ⟨γ27, h271, h272, h270⟩
    | 27, _ => ⟨γ28, h281, h282, h280⟩
    | 28, _ => ⟨γ29, h291, h292, h290⟩
    | 29, _ => ⟨γ30, h301, h302, h300⟩
    | 30, _ => ⟨γ31, h311, h312, h310⟩
    | 31, _ => ⟨γ32, h321, h322, h320⟩
    | 32, _ => ⟨γ33, h331, h332, h330⟩
    | 33, _ => ⟨γ34, h341, h342, h340⟩
    | 34, _ => ⟨γ35, h351, h352, h350⟩
    | 35, _ => ⟨γ36, h361, h362, h360⟩
    | 36, _ => ⟨γ37, h371, h372, h370⟩
    | 37, _ => ⟨γ38, h381, h382, h380⟩
    | 38, _ => ⟨γ39, h391, h392, h390⟩
    | 39, _ => ⟨γ40, h401, h402, h400⟩
    | 40, _ => ⟨γ41, h411, h412, h410⟩
    | 41, _ => ⟨γ42, h421, h422, h420⟩
    | 42, _ => ⟨γ43, h431, h432, h430⟩
    | 43, _ => ⟨γ44, h441, h442, h440⟩
    | 44, _ => ⟨γ45, h451, h452, h450⟩
    | 45, _ => ⟨γ46, h461, h462, h460⟩
    | 46, _ => ⟨γ47, h471, h472, h470⟩
    | 47, _ => ⟨γ48, h481, h482, h480⟩
    | 48, _ => ⟨γ49, h491, h492, h490⟩
    | 49, _ => ⟨γ50, h501, h502, h500⟩
    | 50, _ => ⟨γ51, h511, h512, h510⟩
    | 51, _ => ⟨γ52, h521, h522, h520⟩
    | 52, _ => ⟨γ53, h531, h532, h530⟩
    | 53, _ => ⟨γ54, h541, h542, h540⟩
    | 54, _ => ⟨γ55, h551, h552, h550⟩
    | 55, _ => ⟨γ56, h561, h562, h560⟩
    | 56, _ => ⟨γ57, h571, h572, h570⟩
    | 57, _ => ⟨γ58, h581, h582, h580⟩
    | 58, _ => ⟨γ59, h591, h592, h590⟩
    | 59, _ => ⟨γ60, h601, h602, h600⟩
    | 60, _ => ⟨γ61, h611, h612, h610⟩
    | 61, _ => ⟨γ62, h621, h622, h620⟩
    | 62, _ => ⟨γ63, h631, h632, h630⟩
    | 63, _ => ⟨γ64, h641, h642, h640⟩
    | 64, _ => ⟨γ65, h651, h652, h650⟩
    | 65, _ => ⟨γ66, h661, h662, h660⟩
    | 66, _ => ⟨γ67, h671, h672, h670⟩
    | 67, _ => ⟨γ68, h681, h682, h680⟩
    | 68, _ => ⟨γ69, h691, h692, h690⟩
    | 69, _ => ⟨γ70, h701, h702, h700⟩
    | 70, _ => ⟨γ71, h711, h712, h710⟩
    | 71, _ => ⟨γ72, h721, h722, h720⟩
    | 72, _ => ⟨γ73, h731, h732, h730⟩
    | 73, _ => ⟨γ74, h741, h742, h740⟩
    | 74, _ => ⟨γ75, h751, h752, h750⟩
    | 75, _ => ⟨γ76, h761, h762, h760⟩
    | 76, _ => ⟨γ77, h771, h772, h770⟩
    | 77, _ => ⟨γ78, h781, h782, h780⟩
    | 78, _ => ⟨γ79, h791, h792, h790⟩
    | 79, _ => ⟨γ80, h801, h802, h800⟩
    | 80, _ => ⟨γ81, h811, h812, h810⟩
    | 81, _ => ⟨γ82, h821, h822, h820⟩
    | 82, _ => ⟨γ83, h831, h832, h830⟩
    | 83, _ => ⟨γ84, h841, h842, h840⟩
    | 84, _ => ⟨γ85, h851, h852, h850⟩
    | 85, _ => ⟨γ86, h861, h862, h860⟩
    | 86, _ => ⟨γ87, h871, h872, h870⟩
    | 87, _ => ⟨γ88, h881, h882, h880⟩
    | 88, _ => ⟨γ89, h891, h892, h890⟩
    | 89, _ => ⟨γ90, h901, h902, h900⟩
    | 90, _ => ⟨γ91, h911, h912, h910⟩
    | 91, _ => ⟨γ92, h921, h922, h920⟩
    | 92, _ => ⟨γ93, h931, h932, h930⟩
    | 93, _ => ⟨γ94, h941, h942, h940⟩
    | 94, _ => ⟨γ95, h951, h952, h950⟩
    | 95, _ => ⟨γ96, h961, h962, h960⟩
    | 96, _ => ⟨γ97, h971, h972, h970⟩
    | 97, _ => ⟨γ98, h981, h982, h980⟩
    | 98, _ => ⟨γ99, h991, h992, h990⟩
    | 99, _ => ⟨γ100, h1001, h1002, h1000⟩
    | 100, _ => ⟨γ101, h1011, h1012, h1010⟩
    | 101, _ => ⟨γ102, h1021, h1022, h1020⟩
    | 102, _ => ⟨γ103, h1031, h1032, h1030⟩
    | 103, _ => ⟨γ104, h1041, h1042, h1040⟩
    | 104, _ => ⟨γ105, h1051, h1052, h1050⟩
    | 105, _ => ⟨γ106, h1061, h1062, h1060⟩
    | 106, _ => ⟨γ107, h1071, h1072, h1070⟩
    | 107, _ => ⟨γ108, h1081, h1082, h1080⟩
    | 108, _ => ⟨γ109, h1091, h1092, h1090⟩
    | 109, _ => ⟨γ110, h1101, h1102, h1100⟩
    | 110, _ => ⟨γ111, h1111, h1112, h1110⟩
    | 111, _ => ⟨γ112, h1121, h1122, h1120⟩
    | 112, _ => ⟨γ113, h1131, h1132, h1130⟩
    | 113, _ => ⟨γ114, h1141, h1142, h1140⟩
    | 114, _ => ⟨γ115, h1151, h1152, h1150⟩
    | 115, _ => ⟨γ116, h1161, h1162, h1160⟩
    | 116, _ => ⟨γ117, h1171, h1172, h1170⟩
    | 117, _ => ⟨γ118, h1181, h1182, h1180⟩
    | 118, _ => ⟨γ119, h1191, h1192, h1190⟩
    | 119, _ => ⟨γ120, h1201, h1202, h1200⟩
    | 120, _ => ⟨γ121, h1211, h1212, h1210⟩
    | 121, _ => ⟨γ122, h1221, h1222, h1220⟩
    | 122, _ => ⟨γ123, h1231, h1232, h1230⟩
    | 123, _ => ⟨γ124, h1241, h1242, h1240⟩
    | 124, _ => ⟨γ125, h1251, h1252, h1250⟩
    | 125, _ => ⟨γ126, h1261, h1262, h1260⟩
    | 126, _ => ⟨γ127, h1271, h1272, h1270⟩
    | 127, _ => ⟨γ128, h1281, h1282, h1280⟩
    | 128, _ => ⟨γ129, h1291, h1292, h1290⟩
    | 129, _ => ⟨γ130, h1301, h1302, h1300⟩
    | 130, _ => ⟨γ131, h1311, h1312, h1310⟩
    | 131, _ => ⟨γ132, h1321, h1322, h1320⟩
    | 132, _ => ⟨γ133, h1331, h1332, h1330⟩
    | 133, _ => ⟨γ134, h1341, h1342, h1340⟩
    | 134, _ => ⟨γ135, h1351, h1352, h1350⟩
    | 135, _ => ⟨γ136, h1361, h1362, h1360⟩
    | 136, _ => ⟨γ137, h1371, h1372, h1370⟩
    | 137, _ => ⟨γ138, h1381, h1382, h1380⟩
    | 138, _ => ⟨γ139, h1391, h1392, h1390⟩
    | 139, _ => ⟨γ140, h1401, h1402, h1400⟩
    | 140, _ => ⟨γ141, h1411, h1412, h1410⟩
    | 141, _ => ⟨γ142, h1421, h1422, h1420⟩
    | 142, _ => ⟨γ143, h1431, h1432, h1430⟩
    | k + 143, h => absurd h (fun h' => Nat.lt_irrefl 143 (Nat.lt_of_le_of_lt (Nat.le_add_left 143 k) h'))⟩

/-! ## The exact count and the Riemann hypothesis up to height `308` -/

/-- **The exact count at height `308` by Turing's method**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is
  `2πi·286` — `≤ 286` by `turing_344`, `≥ 286` by the located zeros (`wind_ge`). -/
theorem rh3_ofZ_eqv {a b : Z} (h : Z.Eqv a b) : Q.Eqv (Q.ofZ a) (Q.ofZ b) := Z.mul_respects h (Z.eqv_refl _)

theorem rh3_lt_of_ne {i n : Nat} (hi : i < n + 1) (h : i ≠ n) : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h

theorem count_exact_W308 : Eqv (xiCount rW308_bd cT3) (c2pi * ofR (R.ofQ (Q.ofZ 286))) := by
  obtain ⟨N, hN, hle⟩ := turing_344
  obtain ⟨Ls⟩ := lzsW3
  obtain ⟨m, hm, hw⟩ := wind_ge rW308_bd (by decide) hinW3 286 (xiHolo rW308_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zsW3 Ls) (h0sW3 Ls) (hapW3 Ls) lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (Q.ofZ (Z.ofNat m)))) (c2pi * ofR (R.ofQ (Q.ofZ N))) := eqv_trans (eqv_symm hw) hN
  have hmN : Z.Eqv (Z.ofNat m) N := int_close (R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects e (eqv_refl _))
    (sub_self_zero _)))) (R.ofQ_le (by decide)))
  have h286 : Z.Le 286 N := Z.le_trans (Z.ofNat_le hm) (Z.le_of_eqv hmN)
  have hN' : Z.Eqv N 286 := Z.le_antisymm hle h286
  exact eqv_trans hN (mul_respects (eqv_refl _) (ofR_respects (R.ofQ_eqv (rh3_ofZ_eqv hN'))))

def zsW3b (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) (i : Nat) : ZPt rW308 173 := if i = 286 then p else zs i

theorem zsW3b_last (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) : zsW3b zs p 286 = p := if_pos rfl
theorem zsW3b_lt (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) {i : Nat} (h : i < 286) : zsW3b zs p i = zs i := if_neg (Nat.ne_of_lt h)

/-- **No zero of `ξ` in `rW₃₀₈` is apart from the line**: with the 286 located zeros it would give winding number
  `≥ 287`, against the exact count `286`. -/
theorem no_extra_zeroW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {w : C} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo rW308_bd) lowW308 hw h0
  have h0s : ∀ i, i < 287 → Eqv (Xi (zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 286
    · subst h; rw [zsW3b_last]; exact h0
    · rw [zsW3b_lt _ _ (rh3_lt_of_ne hi h)]; exact h0sW3 Ls i (rh3_lt_of_ne hi h)
  have hre' : ∀ j, j < 286 → R.Le (R.ofQ (invSucc (A' + 7))) (n1 (w + -(zsW3 Ls j).z)) := fun j hj => by
    have e : (zsW3 Ls j).z.re = R.ofQ (invSucc 3) := reW3 Ls hj
    refine R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zsW3 Ls j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zsW3 Ls j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 287 → j < 287 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 7))) (n1 ((zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z +
        -(zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 286
    · subst h1; rw [zsW3b_last, zsW3b_lt _ _ (rh3_lt_of_ne hj (Ne.symm hij))]; exact hre' j (rh3_lt_of_ne hj (Ne.symm hij))
    · by_cases h2 : j = 286
      · subst h2; rw [zsW3b_last, zsW3b_lt _ _ (rh3_lt_of_ne hi hij)]
        exact R.le_of_le_of_eqv (hre' i (rh3_lt_of_ne hi hij)) (n1_sub_comm _ _)
      · rw [zsW3b_lt _ _ (rh3_lt_of_ne hi h1), zsW3b_lt _ _ (rh3_lt_of_ne hj h2)]
        exact R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left 7 A'))) (hapW3 Ls i j (rh3_lt_of_ne hi h1) (rh3_lt_of_ne hj h2) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 287 806 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge rW308_bd (by decide) hinW3 287 (xiHolo rW308_bd) hB _ h0s hap lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (Q.ofZ (Z.ofNat m)))) (c2pi * ofR (R.ofQ (Q.ofZ 286))) := eqv_trans (eqv_symm hwind) count_exact_W308
  have hm286 : Z.Eqv (Z.ofNat m) (Z.ofNat 286) := int_close (R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans
    (add_respects e (eqv_refl _)) (sub_self_zero _)))) (R.ofQ_le (by decide)))
  exact Nat.not_succ_le_self 286 (Eq.subst (motive := fun x => 287 ≤ x) (Z.ofNat_inj hm286) hm)

/-- **The Riemann hypothesis up to height `308`**: every zero `w` of `ξ` in `[−95/2, 48] × [−154, 154]`
  (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 308`) has `Re w = 1/4`, i.e. `Re s = 1/2`, by Turing's count
  (`count_exact_W308`). -/
theorem rh_upto_308T {w : C} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨Ls⟩ := lzsW3
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 1) (Y := R.ofQ 0) fun k => ?_)
  have hq := abs_seq_le w.re (4 * k + 3)
  have eq1 : R.Eqv (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -R.ofQ (invSucc 3))) (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3))) :=
    R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)) (R.abs_ofQ_eqv _)
  cases (inferInstance : Decidable (Q.Le (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)) (invSucc (2 * k + 1)))) with
  | isTrue h =>
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) fun _ => by dsimp only [RE.ev]; pring)))
      (R.le_trans (R.abs_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) hq) (R.le_of_eqv_of_le eq1 (R.ofQ_le h))) ?_
    exact R.le_of_le_of_eqv (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (q_rou k))) (R.eqv_trans (R.ofQ_eqv (q_small_one k)) (R.eqv_symm R.ofQ_add))
  | isFalse h =>
    exfalso
    have hlt := Q.lt_of_not_le h
    have T : R.Le (R.ofQ (Q.abs (w.re.seq (4 * k + 3) + -invSucc 3)))
        (R.abs (R.ofQ (w.re.seq (4 * k + 3)) + -w.re) + R.abs (w.re + -R.ofQ (invSucc 3))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm eq1)) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, R.ofQ (w.re.seq (4 * k + 3)), R.ofQ (invSucc 3)]
        (e1 := .add (.var 1) (.neg (.var 2))) (e2 := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 0) (.neg (.var 2)))) fun _ => by dsimp only [RE.ev]; pring)))
        (R.abs_add_le _ _))
    refine no_extra_zeroW3 Ls hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)


/-! ## `Θ₃₀₈ = 1/2` as a Dedekind cut (follow-up 6e (b)) -/

/-- **The lower cut of `Θ₃₀₈/2`** (`Θ₃₀₈` the supremum of the real parts of the zeros of `ξ` in the box `rW308`, in `s`;
  here `w = s/2`): some zero in the box lies to the right of `q` with a rational margin. -/
def ZCut308 (q : Q) : Prop :=
  ∃ w : C, rW308.In w ∧ Eqv (Xi w) (ofR (R.ofQ 0)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re

/-- The lower cut of a rational `a`, in the same form. -/
def QCut (a q : Q) : Prop := ∃ k : Nat, Q.Le (q + invSucc k) a

/-- **`Θ₃₀₈ = 1/2`**: the lower cut of `Θ₃₀₈/2` is the cut of the rational `1/4`. "⇒" by `rh_upto_308T`, "⇐" by the
  first located zero of `lzsW3` (on the line, in the box). -/
theorem theta308_cut (q : Q) : ZCut308 q ↔ QCut (invSucc 3) q :=
  ⟨fun ⟨_, hw, h0, k, hk⟩ => ⟨k, R.le_of_ofQ_le (R.le_trans hk (R.le_of_eqv (rh_upto_308T hw h0)))⟩,
   fun ⟨k, hk⟩ => by
    obtain ⟨Ls⟩ := lzsW3
    refine ⟨(zsW3 Ls 0).z, (zsW3 Ls 0).hz, h0sW3 Ls 0 (by decide), k, ?_⟩
    rw [reW3 Ls (by decide)]; exact R.ofQ_le hk⟩

end C

end TDLean.PureReal
