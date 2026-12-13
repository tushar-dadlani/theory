/-
  TDLean.Millennium.BSDCubeDerF1867d -- kernel checks `htbDF1867_2` … `lwFDF1867_42` of `BSDCubeDerF1867` (generated; see `BSDCubeDerF1867`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1867a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1867_2 : ∀ i, i < 2000 → TbOKF (4 * (-23528401 : ℤ) + 1) trDF1867 stDF1867 pdDF1867 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1867_3 : ∀ i, i < 2000 → TbOKF (4 * (-23528401 : ℤ) + 1) trDF1867 stDF1867 pdDF1867 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1867_4 : ∀ i, i < 2000 → TbOKF (4 * (-23528401 : ℤ) + 1) trDF1867 stDF1867 pdDF1867 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1867_5 : ∀ i, i < 672 → TbOKF (4 * (-23528401 : ℤ) + 1) trDF1867 stDF1867 pdDF1867 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1867_0 : Q.Le XDF1867_0 (LwE gDF1867 UDF1867 LDF1867 ADF1867 250) := by unfold XDF1867_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_1 : Q.Le XDF1867_1 (LwS gDF1867 (UDF1867.drop 251) (LDF1867.drop 251) (ADF1867.drop 251) 251 250 XDF1867_0) := by
  unfold XDF1867_1 XDF1867_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_2 : Q.Le XDF1867_2 (LwS gDF1867 (UDF1867.drop 501) (LDF1867.drop 501) (ADF1867.drop 501) 501 250 XDF1867_1) := by
  unfold XDF1867_2 XDF1867_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_3 : Q.Le XDF1867_3 (LwS gDF1867 (UDF1867.drop 751) (LDF1867.drop 751) (ADF1867.drop 751) 751 250 XDF1867_2) := by
  unfold XDF1867_3 XDF1867_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_4 : Q.Le XDF1867_4 (LwS gDF1867 (UDF1867.drop 1001) (LDF1867.drop 1001) (ADF1867.drop 1001) 1001 250 XDF1867_3) := by
  unfold XDF1867_4 XDF1867_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_5 : Q.Le XDF1867_5 (LwS gDF1867 (UDF1867.drop 1251) (LDF1867.drop 1251) (ADF1867.drop 1251) 1251 250 XDF1867_4) := by
  unfold XDF1867_5 XDF1867_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_6 : Q.Le XDF1867_6 (LwS gDF1867 (UDF1867.drop 1501) (LDF1867.drop 1501) (ADF1867.drop 1501) 1501 250 XDF1867_5) := by
  unfold XDF1867_6 XDF1867_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_7 : Q.Le XDF1867_7 (LwS gDF1867 (UDF1867.drop 1751) (LDF1867.drop 1751) (ADF1867.drop 1751) 1751 250 XDF1867_6) := by
  unfold XDF1867_7 XDF1867_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_8 : Q.Le XDF1867_8 (LwS gDF1867 (UDF1867.drop 2001) (LDF1867.drop 2001) (ADF1867.drop 2001) 2001 250 XDF1867_7) := by
  unfold XDF1867_8 XDF1867_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_9 : Q.Le XDF1867_9 (LwS gDF1867 (UDF1867.drop 2251) (LDF1867.drop 2251) (ADF1867.drop 2251) 2251 250 XDF1867_8) := by
  unfold XDF1867_9 XDF1867_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_10 : Q.Le XDF1867_10 (LwS gDF1867 (UDF1867.drop 2501) (LDF1867.drop 2501) (ADF1867.drop 2501) 2501 250 XDF1867_9) := by
  unfold XDF1867_10 XDF1867_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_11 : Q.Le XDF1867_11 (LwS gDF1867 (UDF1867.drop 2751) (LDF1867.drop 2751) (ADF1867.drop 2751) 2751 250 XDF1867_10) := by
  unfold XDF1867_11 XDF1867_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_12 : Q.Le XDF1867_12 (LwS gDF1867 (UDF1867.drop 3001) (LDF1867.drop 3001) (ADF1867.drop 3001) 3001 250 XDF1867_11) := by
  unfold XDF1867_12 XDF1867_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_13 : Q.Le XDF1867_13 (LwS gDF1867 (UDF1867.drop 3251) (LDF1867.drop 3251) (ADF1867.drop 3251) 3251 250 XDF1867_12) := by
  unfold XDF1867_13 XDF1867_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_14 : Q.Le XDF1867_14 (LwS gDF1867 (UDF1867.drop 3501) (LDF1867.drop 3501) (ADF1867.drop 3501) 3501 250 XDF1867_13) := by
  unfold XDF1867_14 XDF1867_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_15 : Q.Le XDF1867_15 (LwS gDF1867 (UDF1867.drop 3751) (LDF1867.drop 3751) (ADF1867.drop 3751) 3751 250 XDF1867_14) := by
  unfold XDF1867_15 XDF1867_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_16 : Q.Le XDF1867_16 (LwS gDF1867 (UDF1867.drop 4001) (LDF1867.drop 4001) (ADF1867.drop 4001) 4001 250 XDF1867_15) := by
  unfold XDF1867_16 XDF1867_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_17 : Q.Le XDF1867_17 (LwS gDF1867 (UDF1867.drop 4251) (LDF1867.drop 4251) (ADF1867.drop 4251) 4251 250 XDF1867_16) := by
  unfold XDF1867_17 XDF1867_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_18 : Q.Le XDF1867_18 (LwS gDF1867 (UDF1867.drop 4501) (LDF1867.drop 4501) (ADF1867.drop 4501) 4501 250 XDF1867_17) := by
  unfold XDF1867_18 XDF1867_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_19 : Q.Le XDF1867_19 (LwS gDF1867 (UDF1867.drop 4751) (LDF1867.drop 4751) (ADF1867.drop 4751) 4751 250 XDF1867_18) := by
  unfold XDF1867_19 XDF1867_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_20 : Q.Le XDF1867_20 (LwS gDF1867 (UDF1867.drop 5001) (LDF1867.drop 5001) (ADF1867.drop 5001) 5001 250 XDF1867_19) := by
  unfold XDF1867_20 XDF1867_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_21 : Q.Le XDF1867_21 (LwS gDF1867 (UDF1867.drop 5251) (LDF1867.drop 5251) (ADF1867.drop 5251) 5251 250 XDF1867_20) := by
  unfold XDF1867_21 XDF1867_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_22 : Q.Le XDF1867_22 (LwS gDF1867 (UDF1867.drop 5501) (LDF1867.drop 5501) (ADF1867.drop 5501) 5501 250 XDF1867_21) := by
  unfold XDF1867_22 XDF1867_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_23 : Q.Le XDF1867_23 (LwS gDF1867 (UDF1867.drop 5751) (LDF1867.drop 5751) (ADF1867.drop 5751) 5751 250 XDF1867_22) := by
  unfold XDF1867_23 XDF1867_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_24 : Q.Le XDF1867_24 (LwS gDF1867 (UDF1867.drop 6001) (LDF1867.drop 6001) (ADF1867.drop 6001) 6001 250 XDF1867_23) := by
  unfold XDF1867_24 XDF1867_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_25 : Q.Le XDF1867_25 (LwS gDF1867 (UDF1867.drop 6251) (LDF1867.drop 6251) (ADF1867.drop 6251) 6251 250 XDF1867_24) := by
  unfold XDF1867_25 XDF1867_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_26 : Q.Le XDF1867_26 (LwS gDF1867 (UDF1867.drop 6501) (LDF1867.drop 6501) (ADF1867.drop 6501) 6501 250 XDF1867_25) := by
  unfold XDF1867_26 XDF1867_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_27 : Q.Le XDF1867_27 (LwS gDF1867 (UDF1867.drop 6751) (LDF1867.drop 6751) (ADF1867.drop 6751) 6751 250 XDF1867_26) := by
  unfold XDF1867_27 XDF1867_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_28 : Q.Le XDF1867_28 (LwS gDF1867 (UDF1867.drop 7001) (LDF1867.drop 7001) (ADF1867.drop 7001) 7001 250 XDF1867_27) := by
  unfold XDF1867_28 XDF1867_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_29 : Q.Le XDF1867_29 (LwS gDF1867 (UDF1867.drop 7251) (LDF1867.drop 7251) (ADF1867.drop 7251) 7251 250 XDF1867_28) := by
  unfold XDF1867_29 XDF1867_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_30 : Q.Le XDF1867_30 (LwS gDF1867 (UDF1867.drop 7501) (LDF1867.drop 7501) (ADF1867.drop 7501) 7501 250 XDF1867_29) := by
  unfold XDF1867_30 XDF1867_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_31 : Q.Le XDF1867_31 (LwS gDF1867 (UDF1867.drop 7751) (LDF1867.drop 7751) (ADF1867.drop 7751) 7751 250 XDF1867_30) := by
  unfold XDF1867_31 XDF1867_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_32 : Q.Le XDF1867_32 (LwS gDF1867 (UDF1867.drop 8001) (LDF1867.drop 8001) (ADF1867.drop 8001) 8001 250 XDF1867_31) := by
  unfold XDF1867_32 XDF1867_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_33 : Q.Le XDF1867_33 (LwS gDF1867 (UDF1867.drop 8251) (LDF1867.drop 8251) (ADF1867.drop 8251) 8251 250 XDF1867_32) := by
  unfold XDF1867_33 XDF1867_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_34 : Q.Le XDF1867_34 (LwS gDF1867 (UDF1867.drop 8501) (LDF1867.drop 8501) (ADF1867.drop 8501) 8501 250 XDF1867_33) := by
  unfold XDF1867_34 XDF1867_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_35 : Q.Le XDF1867_35 (LwS gDF1867 (UDF1867.drop 8751) (LDF1867.drop 8751) (ADF1867.drop 8751) 8751 250 XDF1867_34) := by
  unfold XDF1867_35 XDF1867_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_36 : Q.Le XDF1867_36 (LwS gDF1867 (UDF1867.drop 9001) (LDF1867.drop 9001) (ADF1867.drop 9001) 9001 250 XDF1867_35) := by
  unfold XDF1867_36 XDF1867_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_37 : Q.Le XDF1867_37 (LwS gDF1867 (UDF1867.drop 9251) (LDF1867.drop 9251) (ADF1867.drop 9251) 9251 250 XDF1867_36) := by
  unfold XDF1867_37 XDF1867_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_38 : Q.Le XDF1867_38 (LwS gDF1867 (UDF1867.drop 9501) (LDF1867.drop 9501) (ADF1867.drop 9501) 9501 250 XDF1867_37) := by
  unfold XDF1867_38 XDF1867_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_39 : Q.Le XDF1867_39 (LwS gDF1867 (UDF1867.drop 9751) (LDF1867.drop 9751) (ADF1867.drop 9751) 9751 250 XDF1867_38) := by
  unfold XDF1867_39 XDF1867_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_40 : Q.Le XDF1867_40 (LwS gDF1867 (UDF1867.drop 10001) (LDF1867.drop 10001) (ADF1867.drop 10001) 10001 250 XDF1867_39) := by
  unfold XDF1867_40 XDF1867_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_41 : Q.Le XDF1867_41 (LwS gDF1867 (UDF1867.drop 10251) (LDF1867.drop 10251) (ADF1867.drop 10251) 10251 250 XDF1867_40) := by
  unfold XDF1867_41 XDF1867_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1867_42 : Q.Le XDF1867_42 (LwS gDF1867 (UDF1867.drop 10501) (LDF1867.drop 10501) (ADF1867.drop 10501) 10501 171 XDF1867_41) := by
  unfold XDF1867_42 XDF1867_41; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
