/-
  TDLean.Constructive.CxRH308 -- **Turing's method at heights `308` and `344`: the exact zero count of `ξ` up to height
  `308`, and the Riemann hypothesis up to height `308`** (W739).

  `turing_certify_wideF` (W694) on `rT344 = [−95/2, 48] × [154, 172]` (`w = s/2`, sides at `s`-heights `308` and `344`),
  with every hypothesis discharged as at `200`/`235` (W700): the boundary lower bounds by `xi_low_wide` from
  `Re ζ ≥ ½` on the segments (`zre154`, `zre172`), the sides at `308` (`side308`, `far308`) and at `344` (`side344`,
  `far344`), the twenty-two zeros with `308 < t < 344` (`zsT3`, from Riemann–Siegel certificates), `∫_{154}^{172} Θ ≤ 8683`
  (`theta344`), the winding number (`hnz_of`) and the closing inequality (`crit_closeG`). Hence the zero count of `ξ` on
  `[−95/2, 48] × [−154, 154]` is `2πi·N` with `N ≤ 286` (`turing_344`). The `143` zeros below `308` — `79` of W583–W584,
  `20` of W700 and `44` from Riemann–Siegel certificates (`zeros_new_308`) — and their conjugates are `286` points of
  `rW308` pairwise `1/8` apart (`zsW3`, `hapW3`), so **the count is exactly `286`** (`count_exact_W308`, `wind_ge`) and
  every zero of `ξ` there has `Re w = 1/4` (`rh_upto_308T`: **the zeros of `ζ` with `|Im s| ≤ 308`, `−95 ≤ Re s ≤ 96` are
  on the critical line**).

  Nothing here uses `Classical.choice`.

  Split (2026-11-10) so that no Lean process passes 5 GB resident: the first part is `CxRH308A`, the pairwise
  separation `keyW3` is checked row block by row block in `CxRH308K0`–`K12` (`keyW3_blocks`); statements unchanged.
-/
import TDLean.Constructive.CxRH308A
import TDLean.Constructive.CxRH308K0
import TDLean.Constructive.CxRH308K1
import TDLean.Constructive.CxRH308K2
import TDLean.Constructive.CxRH308K3
import TDLean.Constructive.CxRH308K4
import TDLean.Constructive.CxRH308K5
import TDLean.Constructive.CxRH308K6
import TDLean.Constructive.CxRH308K7
import TDLean.Constructive.CxRH308K8
import TDLean.Constructive.CxRH308K9
import TDLean.Constructive.CxRH308K10
import TDLean.Constructive.CxRH308K11
import TDLean.Constructive.CxRH308K12

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

local notation "cT3" => cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3

theorem rhk_ex_add {m r : Nat} (h : m ≤ r) : ∃ s, r = m + s := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨s, hs⟩ := ih; exact ⟨s + 1, congrArg Nat.succ hs⟩

theorem rhk_lt_cancel : ∀ {m s n : Nat}, m + s < m + n → s < n
  | 0, s, n, h => by rwa [Nat.zero_add, Nat.zero_add] at h
  | m + 1, s, n, h => by
    rw [Nat.succ_add, Nat.succ_add] at h; exact rhk_lt_cancel (Nat.lt_of_succ_lt_succ h)

/-- Two adjacent ranges of a Boolean test join (axiom-free). -/
theorem rhk_join {f : Nat → Bool} {a m n : Nat} (h1 : ∀ r, r < m → f (a + r) = true)
    (h2 : ∀ r, r < n → f (a + m + r) = true) : ∀ r, r < m + n → f (a + r) = true := fun r hr =>
  match Nat.decLt r m with
  | isTrue h => h1 r h
  | isFalse h => by
    obtain ⟨s, hs⟩ := rhk_ex_add (Nat.ge_of_not_lt h)
    subst hs
    rw [← Nat.add_assoc]; exact h2 s (rhk_lt_cancel hr)

/-- The thirteen row blocks `CxRH308K0`–`K12` cover every row `i < 286`. -/
theorem keyW3_all : ∀ i, i < 286 → keyRowW i = true := by
  have s1 : ∀ r, r < 22 → keyRowW (0 + r) = true := keyW3_b0
  have s2 : ∀ r, r < 44 → keyRowW (0 + r) = true := rhk_join (m := 22) (n := 22) s1 keyW3_b1
  have s3 : ∀ r, r < 66 → keyRowW (0 + r) = true := rhk_join (m := 44) (n := 22) s2 keyW3_b2
  have s4 : ∀ r, r < 88 → keyRowW (0 + r) = true := rhk_join (m := 66) (n := 22) s3 keyW3_b3
  have s5 : ∀ r, r < 110 → keyRowW (0 + r) = true := rhk_join (m := 88) (n := 22) s4 keyW3_b4
  have s6 : ∀ r, r < 132 → keyRowW (0 + r) = true := rhk_join (m := 110) (n := 22) s5 keyW3_b5
  have s7 : ∀ r, r < 154 → keyRowW (0 + r) = true := rhk_join (m := 132) (n := 22) s6 keyW3_b6
  have s8 : ∀ r, r < 176 → keyRowW (0 + r) = true := rhk_join (m := 154) (n := 22) s7 keyW3_b7
  have s9 : ∀ r, r < 198 → keyRowW (0 + r) = true := rhk_join (m := 176) (n := 22) s8 keyW3_b8
  have s10 : ∀ r, r < 220 → keyRowW (0 + r) = true := rhk_join (m := 198) (n := 22) s9 keyW3_b9
  have s11 : ∀ r, r < 242 → keyRowW (0 + r) = true := rhk_join (m := 220) (n := 22) s10 keyW3_b10
  have s12 : ∀ r, r < 264 → keyRowW (0 + r) = true := rhk_join (m := 242) (n := 22) s11 keyW3_b11
  have s13 : ∀ r, r < 286 → keyRowW (0 + r) = true := rhk_join (m := 264) (n := 22) s12 keyW3_b12
  intro i hi
  have := s13 i hi
  rwa [Nat.zero_add] at this

/-- The intervals (and their conjugates) are pairwise `1/8` apart in `w`. -/
theorem keyW3 : ∀ i, i < 286 → ∀ j, j < 286 → i ≠ j →
    Q.Le (ivHiW i + invSucc 7) (ivLoW j) ∨ Q.Le (ivHiW j + invSucc 7) (ivLoW i) := fun i hi =>
  of_decide_eq_true (keyW3_all i hi)

theorem hapW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) : ∀ i j, i < 286 → j < 286 → i ≠ j →
    R.Le (R.ofQ (invSucc 7)) (norm ((zsW3 Ls i).z + -(zsW3 Ls j).z)) := fun i j hi hj hij => by
  rcases keyW3 i hi j hj hij with h | h
  · exact apart_of_im_gapE (imW3 Ls hi).2 (imW3 Ls hj).1 h
  · exact R.le_of_le_of_eqv (apart_of_im_gapE (imW3 Ls hj).2 (imW3 Ls hi).1 h) (norm_sub_comm _ _)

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
    | k + 143, h => absurd h (by omega)⟩

/-! ## The exact count and the Riemann hypothesis up to height `308` -/

/-- **The exact count at height `308` by Turing's method**: the zero count of `ξ` on `[−95/2, 48] × [−154, 154]` is
  `2πi·286` — `≤ 286` by `turing_344`, `≥ 286` by the located zeros (`wind_ge`). -/
theorem count_exact_W308 : Eqv (xiCount rW308_bd cT3) (c2pi * ofR (R.ofQ (ofInt 286))) := by
  obtain ⟨N, hN, hle⟩ := turing_344
  obtain ⟨Ls⟩ := lzsW3
  obtain ⟨m, hm, hw⟩ := wind_ge rW308_bd (by decide) hinW3 286 (xiHolo rW308_bd)
    (xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)) (zsW3 Ls) (h0sW3 Ls) (hapW3 Ls) lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt N))) := eqv_trans (eqv_symm hw) hN
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  have hN' : N = 286 := by omega
  subst hN'
  exact hN

def zsW3b (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) (i : Nat) : ZPt rW308 173 := if i = 286 then p else zs i

theorem zsW3b_last (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) : zsW3b zs p 286 = p := by simp [zsW3b]
theorem zsW3b_lt (zs : Nat → ZPt rW308 173) (p : ZPt rW308 173) {i : Nat} (h : i < 286) : zsW3b zs p i = zs i := by
  simp [zsW3b, Nat.ne_of_lt h]

/-- **No zero of `ξ` in `rW₃₀₈` is apart from the line**: with the 286 located zeros it would give winding number
  `≥ 287`, against the exact count `286`. -/
theorem no_extra_zeroW3 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {w : Cx} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {A' : Nat}
    (hre : R.Le (R.ofQ (invSucc A')) (R.abs (w.re + -R.ofQ (invSucc 3)))) : False := by
  have hmar := margin_sides (xiHolo rW308_bd) lowW308 hw h0
  have h0s : ∀ i, i < 287 → Eqv (Xi (zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z) (ofR (R.ofQ 0)) := by
    intro i hi
    by_cases h : i = 286
    · subst h; rw [zsW3b_last]; exact h0
    · rw [zsW3b_lt _ _ (by omega)]; exact h0sW3 Ls i (by omega)
  have hre' : ∀ j, j < 286 → R.Le (R.ofQ (invSucc (A' + 7))) (norm (w + -(zsW3 Ls j).z)) := fun j hj => by
    have e : (zsW3 Ls j).z.re = R.ofQ (invSucc 3) := reW3 Ls hj
    refine R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (R.le_trans hre
      (R.le_trans ?_ (abs_re_le (w + -(zsW3 Ls j).z))))
    show R.Le (R.abs (w.re + -R.ofQ (invSucc 3))) (R.abs (w.re + -(zsW3 Ls j).z.re))
    rw [e]; exact R.le_refl _
  have hap : ∀ i j, i < 287 → j < 287 → i ≠ j →
      R.Le (R.ofQ (invSucc (A' + 7))) (norm ((zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) i).z +
        -(zsW3b (zsW3 Ls) (ZPt.ofMargin rW308_bd hw hmar) j).z)) := by
    intro i j hi hj hij
    by_cases h1 : i = 286
    · subst h1; rw [zsW3b_last, zsW3b_lt _ _ (by omega)]; exact hre' j (by omega)
    · by_cases h2 : j = 286
      · subst h2; rw [zsW3b_last, zsW3b_lt _ _ (by omega)]
        exact R.le_of_le_of_eqv (hre' i (by omega)) (norm_sub_comm _ _)
      · rw [zsW3b_lt _ _ (by omega), zsW3b_lt _ _ (by omega)]
        exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hapW3 Ls i j (by omega) (by omega) hij)
  have hB : HoloR (bigSq (invSucc 3) 0 (4 * pw32 287 806 - 1)) Xi Xid := xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) _)
  obtain ⟨m, hm, hwind⟩ := wind_ge rW308_bd (by decide) hinW3 287 (xiHolo rW308_bd) hB _ h0s hap lowW308
  have e : Eqv (c2pi * ofR (R.ofQ (ofInt (m : Int)))) (c2pi * ofR (R.ofQ (ofInt 286))) := eqv_trans (eqv_symm hwind) count_exact_W308
  have := int_close (R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
    (R.ofQ_le (by decide)))
  omega

/-- **The Riemann hypothesis up to height `308`**: every zero `w` of `ξ` in `[−95/2, 48] × [−154, 154]`
  (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 308`) has `Re w = 1/4`, i.e. `Re s = 1/2`, by Turing's count
  (`count_exact_W308`). -/
theorem rh_upto_308T {w : Cx} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ (invSucc 3)) := by
  obtain ⟨Ls⟩ := lzsW3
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
    refine no_extra_zeroW3 Ls hw h0 (A' := 4 * k + 3) ?_
    refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (4 * k + 3))) ?_
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (q_two_quarter k)))) ?_
    refine R.le_trans (R.ofQ_le (Q.le_of_lt hlt)) (R.le_trans T ?_)
    exact R.le_of_le_of_eqv (R.add_le_add hq (R.le_refl _)) (R.add_commW _ _)

end Cx

end TDLean.Constructive
