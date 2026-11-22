/-
  TDLean.Constructive.CxBudNeg1 -- **W1244: the archimedean place is short by `4a − 1` dimensions, `a = 1/2, 3/4, 1, 5/4, 3/2`**
  (move 20, axis B, item C1).

  For `k` hats of half-width `1/4` (support `[−1/4, k/4]`, length `2a = (k+1)/4`, i.e. `PWL(a)` after centring) and
  `m = (k−1)/2 = 4a − 1` explicit integer columns `v_a` (rounded generalized eigenvectors of the Toeplitz pencil), the
  archimedean part of Weil's form is negative definite on their span:
  `Re gwInf(budG k V y) ≤ −δ·Σ y_a²` for every real `y` (criterion `Cx.budNeg_of`, W1240; entries W1241–W1243;
  the box of `−M − δ·I` from one Boolean check per row, a Gershgorin/Bareiss Gram certificate).
  * **`Cx.arch_negdim_a1_2`**: `a = 1/2`, `k = 3`, `m = 1`.
  * **`Cx.arch_negdim_a3_4`**: `a = 3/4`, `k = 5`, `m = 2`.
  * **`Cx.arch_negdim_a1`**: `a = 1`, `k = 7`, `m = 3`.
  * **`Cx.arch_negdim_a5_4`**: `a = 5/4`, `k = 9`, `m = 4`.
  * **`Cx.arch_negdim_a3_2`**: `a = 3/2`, `k = 11`, `m = 5`.

  Unconditional statements about the archimedean place alone (pole + log π + digamma); they say nothing about the zeros.
  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBudEnt3

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-! ## `a = 1/2`: `k = 3`, `m = 1` -/

/-- The 1 integer columns (length 3). -/
def buV3 : List (List Int) := [[10000, 0, (-10000)]]
abbrev bud3 : Q := qi 10000000
def buNl3_0 : List PureReal.Q := [(PureReal.Q.frac 5624395062834453125 549755813887)]
def buNh3_0 : List PureReal.Q := [(PureReal.Q.frac 5624395062886796875 549755813887)]
def buNL3 : List (List PureReal.Q) := [buNl3_0]
def buNH3 : List (List PureReal.Q) := [buNh3_0]
def buK3 : List (List PureReal.Z) := [[⟨1023071502070,0⟩]]
def buRho3 : List (List PureReal.Z) := [[⟨6,0⟩]]
theorem buR3_0 : bRowOK buD buDp 3 budLo budHi buV3 bud3 0 (List.range 1) buNl3_0 buNh3_0 = true := by decide +kernel
theorem buG3 : PureReal.Ram.gramCert 1 100000 6 10230717 buK3 buRho3 buNL3 buNH3 = true := by decide +kernel

/-- **The archimedean part is negative definite on a 1-dimensional subspace of `PWL(1/2)`**: for every real
    `y` of length 1, `Re gwInf(budG 3 buV3 y) ≤ −10000000·Σ y_a²`, where `budG 3 buV3 y` is the weight of
    `f ∗ f̃`, `f = Σ_a y_a Σ_j (buV3)_{a,j}·hat(4(x − j/4))`. -/
theorem arch_negdim_a1_2 (y : List R) (hy : y.length = 1) :
    R.Le (gwInf (budG 3 buV3 y)).re (-(R.ofQ bud3 * innerC y y)) :=
  budNeg_of buD buDp 3 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) buV3 bud3
    (LO := buNL3) (HI := buNH3) ⟨buR3_0, trivial⟩ buG3 y hy

/-! ## `a = 3/4`: `k = 5`, `m = 2` -/

/-- The 2 integer columns (length 5). -/
def buV5 : List (List Int) := [[(-10000), (-6494), 0, 6494, 10000], [5352, (-4439), (-10000), (-4439), 5352]]
abbrev bud5 : Q := qi 10000000
def buNl5_0 : List PureReal.Q := [(PureReal.Q.frac 4341476727112163137001 35184372088831), (PureReal.Q.frac (-6248829547) 70368744177663)]
def buNh5_0 : List PureReal.Q := [(PureReal.Q.frac 4341476727118758260207 35184372088831), (PureReal.Q.frac 6248829547 70368744177663)]
def buNl5_1 : List PureReal.Q := [(PureReal.Q.frac (-6248829547) 70368744177663), (PureReal.Q.frac 8619434441645902688487 562949953421311)]
def buNh5_1 : List PureReal.Q := [(PureReal.Q.frac 6248829547 70368744177663), (PureReal.Q.frac 8619434441747756210943 562949953421311)]
def buNL5 : List (List PureReal.Q) := [buNl5_0, buNl5_1]
def buNH5 : List (List PureReal.Q) := [buNh5_0, buNh5_1]
def buK5 : List (List PureReal.Z) := [[⟨1233921900369,0⟩, ⟨0,0⟩], [⟨0,0⟩, ⟨153111913223,0⟩]]
def buRho5 : List (List PureReal.Z) := [[⟨3,0⟩, ⟨2,0⟩], [⟨2,0⟩, ⟨3,0⟩]]
theorem buR5_0 : bRowOK buD buDp 5 budLo budHi buV5 bud5 0 (List.range 2) buNl5_0 buNh5_0 = true := by decide +kernel
theorem buR5_1 : bRowOK buD buDp 5 budLo budHi buV5 bud5 1 (List.range 2) buNl5_1 buNh5_1 = true := by decide +kernel
theorem buG5 : PureReal.Ram.gramCert 2 10000 5 123392192 buK5 buRho5 buNL5 buNH5 = true := by decide +kernel

/-- **The archimedean part is negative definite on a 2-dimensional subspace of `PWL(3/4)`**: for every real
    `y` of length 2, `Re gwInf(budG 5 buV5 y) ≤ −10000000·Σ y_a²`, where `budG 5 buV5 y` is the weight of
    `f ∗ f̃`, `f = Σ_a y_a Σ_j (buV5)_{a,j}·hat(4(x − j/4))`. -/
theorem arch_negdim_a3_4 (y : List R) (hy : y.length = 2) :
    R.Le (gwInf (budG 5 buV5 y)).re (-(R.ofQ bud5 * innerC y y)) :=
  budNeg_of buD buDp 5 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) buV5 bud5
    (LO := buNL5) (HI := buNH5) ⟨buR5_0, buR5_1, trivial⟩ buG5 y hy

/-! ## `a = 1`: `k = 7`, `m = 3` -/

/-- The 3 integer columns (length 7). -/
def buV7 : List (List Int) := [[10000, 7881, 4815, 0, (-4815), (-7881), (-10000)], [6882, 845, (-6504), (-10000), (-6504), 845, 6882], [(-8888), 3327, 10000, 0, (-10000), (-3327), 8888]]
abbrev bud7 : Q := qi 8000000
def buNl7_0 : List PureReal.Q := [(PureReal.Q.frac 169356116228786876450869 562949953421311), (PureReal.Q.frac (-66141991437) 562949953421311), (PureReal.Q.frac 460824175994612303 140737488355327)]
def buNh7_0 : List PureReal.Q := [(PureReal.Q.frac 169356116228951643733921 562949953421311), (PureReal.Q.frac 66141991437 562949953421311), (PureReal.Q.frac 57603026938317735 17592186044415)]
def buNl7_1 : List PureReal.Q := [(PureReal.Q.frac (-66141991437) 562949953421311), (PureReal.Q.frac 381811969689394413707 4398046511103), (PureReal.Q.frac (-70017478921) 562949953421311)]
def buNh7_1 : List PureReal.Q := [(PureReal.Q.frac 66141991437 562949953421311), (PureReal.Q.frac 6108991515046605264307 70368744177663), (PureReal.Q.frac 70017478921 562949953421311)]
def buNl7_2 : List PureReal.Q := [(PureReal.Q.frac 460824175994612303 140737488355327), (PureReal.Q.frac (-70017478921) 562949953421311), (PureReal.Q.frac 5328050869484805626743 562949953421311)]
def buNh7_2 : List PureReal.Q := [(PureReal.Q.frac 57603026938317735 17592186044415), (PureReal.Q.frac 70017478921 562949953421311), (PureReal.Q.frac 5328050869643351278075 562949953421311)]
def buNL7 : List (List PureReal.Q) := [buNl7_0, buNl7_1, buNl7_2]
def buNH7 : List (List PureReal.Q) := [buNh7_0, buNh7_1, buNh7_2]
def buK7 : List (List PureReal.Z) := [[⟨3008368953574,0⟩, ⟨0,0⟩, ⟨32743528,0⟩], [⟨0,0⟩, ⟨868139908766,0⟩, ⟨0,0⟩], [⟨32743528,0⟩, ⟨0,0⟩, ⟨94645196028,0⟩]]
def buRho7 : List (List PureReal.Z) := [[⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩], [⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩], [⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩]]
theorem buR7_0 : bRowOK buD buDp 7 budLo budHi buV7 bud7 0 (List.range 3) buNl7_0 buNh7_0 = true := by decide +kernel
theorem buR7_1 : bRowOK buD buDp 7 budLo budHi buV7 bud7 1 (List.range 3) buNl7_1 buNh7_1 = true := by decide +kernel
theorem buR7_2 : bRowOK buD buDp 7 budLo budHi buV7 bud7 2 (List.range 3) buNl7_2 buNh7_2 = true := by decide +kernel
theorem buG7 : PureReal.Ram.gramCert 3 10000 9 300836897 buK7 buRho7 buNL7 buNH7 = true := by decide +kernel

/-- **The archimedean part is negative definite on a 3-dimensional subspace of `PWL(1)`**: for every real
    `y` of length 3, `Re gwInf(budG 7 buV7 y) ≤ −8000000·Σ y_a²`, where `budG 7 buV7 y` is the weight of
    `f ∗ f̃`, `f = Σ_a y_a Σ_j (buV7)_{a,j}·hat(4(x − j/4))`. -/
theorem arch_negdim_a1 (y : List R) (hy : y.length = 3) :
    R.Le (gwInf (budG 7 buV7 y)).re (-(R.ofQ bud7 * innerC y y)) :=
  budNeg_of buD buDp 7 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) buV7 bud7
    (LO := buNL7) (HI := buNH7) ⟨buR7_0, buR7_1, buR7_2, trivial⟩ buG7 y hy

/-! ## `a = 5/4`: `k = 9`, `m = 4` -/

/-- The 4 integer columns (length 9). -/
def buV9 : List (List Int) := [[10000, 7888, 6323, 3343, 0, (-3343), (-6323), (-7888), (-10000)], [7254, 3451, (-2218), (-7776), (-10000), (-7776), (-2218), 3451, 7254], [(-10000), (-1083), 9144, 9989, 0, (-9989), (-9144), 1083, 10000], [7451, (-4992), (-10000), 688, 9001, 688, (-10000), (-4992), 7451]]
abbrev bud9 : Q := qi 9000000
def buNl9_0 : List PureReal.Q := [(PureReal.Q.frac 293222597529317923287585 562949953421311), (PureReal.Q.frac (-168889697973) 1125899906842623), (PureReal.Q.frac (-1569596228715113495) 140737488355327), (PureReal.Q.frac (-100056566849) 562949953421311)]
def buNh9_0 : List PureReal.Q := [(PureReal.Q.frac 293222597529527102631373 562949953421311), (PureReal.Q.frac 168889697973 1125899906842623), (PureReal.Q.frac (-6278384704462500109) 562949953421311), (PureReal.Q.frac 100056566849 562949953421311)]
def buNl9_1 : List PureReal.Q := [(PureReal.Q.frac (-168889697973) 1125899906842623), (PureReal.Q.frac 102082558238254537577851 562949953421311), (PureReal.Q.frac (-52257177805) 281474976710655), (PureReal.Q.frac 1683855856028013211 562949953421311)]
def buNh9_1 : List PureReal.Q := [(PureReal.Q.frac 168889697973 1125899906842623), (PureReal.Q.frac 102082558238441561040447 562949953421311), (PureReal.Q.frac 52257177805 281474976710655), (PureReal.Q.frac 26310250676205459 8796093022207)]
def buNl9_2 : List PureReal.Q := [(PureReal.Q.frac (-1569596228715113495) 140737488355327), (PureReal.Q.frac (-52257177805) 281474976710655), (PureReal.Q.frac 7805701682794761097093 70368744177663), (PureReal.Q.frac (-27798649833) 140737488355327)]
def buNh9_2 : List PureReal.Q := [(PureReal.Q.frac (-6278384704462500109) 562949953421311), (PureReal.Q.frac 52257177805 281474976710655), (PureReal.Q.frac 7805701682824966701975 70368744177663), (PureReal.Q.frac 27798649833 140737488355327)]
def buNl9_3 : List PureReal.Q := [(PureReal.Q.frac (-100056566849) 562949953421311), (PureReal.Q.frac 1683855856028013211 562949953421311), (PureReal.Q.frac (-27798649833) 140737488355327), (PureReal.Q.frac 1534277558300426362091 140737488355327)]
def buNh9_3 : List PureReal.Q := [(PureReal.Q.frac 100056566849 562949953421311), (PureReal.Q.frac 26310250676205459 8796093022207), (PureReal.Q.frac 27798649833 140737488355327), (PureReal.Q.frac 12274220466814165460335 1125899906842623)]
def buNL9 : List (List PureReal.Q) := [buNl9_0, buNl9_1, buNl9_2, buNl9_3]
def buNH9 : List (List PureReal.Q) := [buNh9_0, buNh9_1, buNh9_2, buNh9_3]
def buK9 : List (List PureReal.Z) := [[⟨5208679665881,0⟩, ⟨0,0⟩, ⟨0,111526518⟩, ⟨0,0⟩], [⟨0,0⟩, ⟨1813350505102,0⟩, ⟨0,0⟩, ⟨29911290,0⟩], [⟨0,111526518⟩, ⟨0,0⟩, ⟨1109256925646,0⟩, ⟨0,0⟩], [⟨0,0⟩, ⟨29911290,0⟩, ⟨0,0⟩, ⟨109016977371,0⟩]]
def buRho9 : List (List PureReal.Z) := [[⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩], [⟨3,0⟩, ⟨4,0⟩, ⟨3,0⟩, ⟨3,0⟩], [⟨3,0⟩, ⟨3,0⟩, ⟨4,0⟩, ⟨3,0⟩], [⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩, ⟨3,0⟩]]
theorem buR9_0 : bRowOK buD buDp 9 budLo budHi buV9 bud9 0 (List.range 4) buNl9_0 buNh9_0 = true := by decide +kernel
theorem buR9_1 : bRowOK buD buDp 9 budLo budHi buV9 bud9 1 (List.range 4) buNl9_1 buNh9_1 = true := by decide +kernel
theorem buR9_2 : bRowOK buD buDp 9 budLo budHi buV9 bud9 2 (List.range 4) buNl9_2 buNh9_2 = true := by decide +kernel
theorem buR9_3 : bRowOK buD buDp 9 budLo budHi buV9 bud9 3 (List.range 4) buNl9_3 buNh9_3 = true := by decide +kernel
theorem buG9 : PureReal.Ram.gramCert 4 10000 13 520867968 buK9 buRho9 buNL9 buNH9 = true := by decide +kernel

/-- **The archimedean part is negative definite on a 4-dimensional subspace of `PWL(5/4)`**: for every real
    `y` of length 4, `Re gwInf(budG 9 buV9 y) ≤ −9000000·Σ y_a²`, where `budG 9 buV9 y` is the weight of
    `f ∗ f̃`, `f = Σ_a y_a Σ_j (buV9)_{a,j}·hat(4(x − j/4))`. -/
theorem arch_negdim_a5_4 (y : List R) (hy : y.length = 4) :
    R.Le (gwInf (budG 9 buV9 y)).re (-(R.ofQ bud9 * innerC y y)) :=
  budNeg_of buD buDp 9 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) buV9 bud9
    (LO := buNL9) (HI := buNH9) ⟨buR9_0, buR9_1, buR9_2, buR9_3, trivial⟩ buG9 y hy

/-! ## `a = 3/2`: `k = 11`, `m = 5` -/

/-- The 5 integer columns (length 11). -/
def buV11 : List (List Int) := [[(-10000), (-7570), (-6647), (-4617), (-2400), 0, 2400, 4617, 6647, 7570, 10000], [7326, 4691, 653, (-4465), (-8477), (-10000), (-8477), (-4465), 653, 4691, 7326], [(-8823), (-3272), 4780, 10000, 7930, 0, (-7930), (-10000), (-4780), 3272, 8823], [8378, (-1221), (-10000), (-7707), 3207, 9362, 3207, (-7707), (-10000), (-1221), 8378], [8614, (-4561), (-10000), 1815, 9993, 0, (-9993), (-1815), 10000, 4561, (-8614)]]
abbrev bud11 : Q := qi 8000000
def buNl11_0 : List PureReal.Q := [(PureReal.Q.frac 445754700723553095991679 562949953421311), (PureReal.Q.frac (-184296722059) 1125899906842623), (PureReal.Q.frac 5548904930814789503 281474976710655), (PureReal.Q.frac (-117821144661) 562949953421311), (PureReal.Q.frac 11798572864084011697 562949953421311)]
def buNh11_0 : List PureReal.Q := [(PureReal.Q.frac 445754700723789405686329 562949953421311), (PureReal.Q.frac 184296722059 1125899906842623), (PureReal.Q.frac 11097810093430342349 562949953421311), (PureReal.Q.frac 117821144661 562949953421311), (PureReal.Q.frac 11798573106685491409 562949953421311)]
def buNl11_1 : List PureReal.Q := [(PureReal.Q.frac (-184296722059) 1125899906842623), (PureReal.Q.frac 41849969968082980389767 140737488355327), (PureReal.Q.frac (-29772772647) 140737488355327), (PureReal.Q.frac 1318440461667160243 562949953421311), (PureReal.Q.frac (-116903077901) 562949953421311)]
def buNh11_1 : List PureReal.Q := [(PureReal.Q.frac 184296722059 1125899906842623), (PureReal.Q.frac 83699939936280817792437 281474976710655), (PureReal.Q.frac 29772772647 140737488355327), (PureReal.Q.frac 1318440705789011811 562949953421311), (PureReal.Q.frac 116903077901 562949953421311)]
def buNl11_2 : List PureReal.Q := [(PureReal.Q.frac 5548904930814789503 281474976710655), (PureReal.Q.frac (-29772772647) 140737488355327), (PureReal.Q.frac 108256257011542209517937 562949953421311), (PureReal.Q.frac (-34970278323) 140737488355327), (PureReal.Q.frac 1454945256945550541 281474976710655)]
def buNh11_2 : List PureReal.Q := [(PureReal.Q.frac 11097810093430342349 562949953421311), (PureReal.Q.frac 29772772647 140737488355327), (PureReal.Q.frac 54128128505907669382039 281474976710655), (PureReal.Q.frac 34970278323 140737488355327), (PureReal.Q.frac 727472696498926201 140737488355327)]
def buNl11_3 : List PureReal.Q := [(PureReal.Q.frac (-117821144661) 562949953421311), (PureReal.Q.frac 1318440461667160243 562949953421311), (PureReal.Q.frac (-34970278323) 140737488355327), (PureReal.Q.frac 50447041149404298276471 562949953421311), (PureReal.Q.frac (-17358408923) 70368744177663)]
def buNh11_3 : List PureReal.Q := [(PureReal.Q.frac 117821144661 562949953421311), (PureReal.Q.frac 1318440705789011811 562949953421311), (PureReal.Q.frac 34970278323 140737488355327), (PureReal.Q.frac 50447041149689318934219 562949953421311), (PureReal.Q.frac 17358408923 70368744177663)]
def buNl11_4 : List PureReal.Q := [(PureReal.Q.frac 11798572864084011697 562949953421311), (PureReal.Q.frac (-116903077901) 562949953421311), (PureReal.Q.frac 1454945256945550541 281474976710655), (PureReal.Q.frac (-17358408923) 70368744177663), (PureReal.Q.frac 2499898828102716562649 281474976710655)]
def buNh11_4 : List PureReal.Q := [(PureReal.Q.frac 11798573106685491409 562949953421311), (PureReal.Q.frac 116903077901 562949953421311), (PureReal.Q.frac 727472696498926201 140737488355327), (PureReal.Q.frac 17358408923 70368744177663), (PureReal.Q.frac 1249949414119990871165 140737488355327)]
def buNL11 : List (List PureReal.Q) := [buNl11_0, buNl11_1, buNl11_2, buNl11_3, buNl11_4]
def buNH11 : List (List PureReal.Q) := [buNh11_0, buNh11_1, buNh11_2, buNh11_3, buNh11_4]
def buK11 : List (List PureReal.Z) := [[⟨7918194113253,0⟩, ⟨0,0⟩, ⟨197136707,0⟩, ⟨0,0⟩, ⟨209584758,0⟩], [⟨0,0⟩, ⟨2973619215262,0⟩, ⟨0,0⟩, ⟨23420209,0⟩, ⟨0,0⟩], [⟨197136707,0⟩, ⟨0,0⟩, ⟨1923017425506,0⟩, ⟨0,0⟩, ⟨51690042,0⟩], [⟨0,0⟩, ⟨23420209,0⟩, ⟨0,0⟩, ⟨896119465735,0⟩, ⟨0,0⟩], [⟨209584758,0⟩, ⟨0,0⟩, ⟨51690042,0⟩, ⟨0,0⟩, ⟨88814247625,0⟩]]
def buRho11 : List (List PureReal.Z) := [[⟨4,0⟩, ⟨3,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩], [⟨3,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩], [⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩], [⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩], [⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩, ⟨4,0⟩]]
theorem buR11_0 : bRowOK buD buDp 11 budLo budHi buV11 bud11 0 (List.range 5) buNl11_0 buNh11_0 = true := by decide +kernel
theorem buR11_1 : bRowOK buD buDp 11 budLo budHi buV11 bud11 1 (List.range 5) buNl11_1 buNh11_1 = true := by decide +kernel
theorem buR11_2 : bRowOK buD buDp 11 budLo budHi buV11 bud11 2 (List.range 5) buNl11_2 buNh11_2 = true := by decide +kernel
theorem buR11_3 : bRowOK buD buDp 11 budLo budHi buV11 bud11 3 (List.range 5) buNl11_3 buNh11_3 = true := by decide +kernel
theorem buR11_4 : bRowOK buD buDp 11 budLo budHi buV11 bud11 4 (List.range 5) buNl11_4 buNh11_4 = true := by decide +kernel
theorem buG11 : PureReal.Ram.gramCert 5 10000 20 791819413 buK11 buRho11 buNL11 buNH11 = true := by decide +kernel

/-- **The archimedean part is negative definite on a 5-dimensional subspace of `PWL(3/2)`**: for every real
    `y` of length 5, `Re gwInf(budG 11 buV11 y) ≤ −8000000·Σ y_a²`, where `budG 11 buV11 y` is the weight of
    `f ∗ f̃`, `f = Σ_a y_a Σ_j (buV11)_{a,j}·hat(4(x − j/4))`. -/
theorem arch_negdim_a3_2 (y : List R) (hy : y.length = 5) :
    R.Le (gwInf (budG 11 buV11 y)).re (-(R.ofQ bud11 * innerC y y)) :=
  budNeg_of buD buDp 11 budLo budHi (fun l hl => budBox l (Nat.lt_of_lt_of_le hl (by decide))) buV11 bud11
    (LO := buNL11) (HI := buNH11) ⟨buR11_0, buR11_1, buR11_2, buR11_3, buR11_4, trivial⟩ buG11 y hy

end Cx

end TDLean.Constructive
