/-
  TDLean.Millennium.BSDCubeDerF1723d -- kernel checks `htbDF1723_2` … `lwFDF1723_42` of `BSDCubeDerF1723` (generated; see `BSDCubeDerF1723`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1723a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1723_2 : ∀ i, i < 2000 → TbOKF (4 * (-20038921 : ℤ) + 1) trDF1723 stDF1723 pdDF1723 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1723_3 : ∀ i, i < 2000 → TbOKF (4 * (-20038921 : ℤ) + 1) trDF1723 stDF1723 pdDF1723 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1723_4 : ∀ i, i < 2000 → TbOKF (4 * (-20038921 : ℤ) + 1) trDF1723 stDF1723 pdDF1723 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1723_5 : ∀ i, i < 744 → TbOKF (4 * (-20038921 : ℤ) + 1) trDF1723 stDF1723 pdDF1723 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1723_0 : Q.Le XDF1723_0 (LwE gDF1723 UDF1723 LDF1723 ADF1723 250) := by unfold XDF1723_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_1 : Q.Le XDF1723_1 (LwS gDF1723 (UDF1723.drop 251) (LDF1723.drop 251) (ADF1723.drop 251) 251 250 XDF1723_0) := by
  unfold XDF1723_1 XDF1723_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_2 : Q.Le XDF1723_2 (LwS gDF1723 (UDF1723.drop 501) (LDF1723.drop 501) (ADF1723.drop 501) 501 250 XDF1723_1) := by
  unfold XDF1723_2 XDF1723_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_3 : Q.Le XDF1723_3 (LwS gDF1723 (UDF1723.drop 751) (LDF1723.drop 751) (ADF1723.drop 751) 751 250 XDF1723_2) := by
  unfold XDF1723_3 XDF1723_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_4 : Q.Le XDF1723_4 (LwS gDF1723 (UDF1723.drop 1001) (LDF1723.drop 1001) (ADF1723.drop 1001) 1001 250 XDF1723_3) := by
  unfold XDF1723_4 XDF1723_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_5 : Q.Le XDF1723_5 (LwS gDF1723 (UDF1723.drop 1251) (LDF1723.drop 1251) (ADF1723.drop 1251) 1251 250 XDF1723_4) := by
  unfold XDF1723_5 XDF1723_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_6 : Q.Le XDF1723_6 (LwS gDF1723 (UDF1723.drop 1501) (LDF1723.drop 1501) (ADF1723.drop 1501) 1501 250 XDF1723_5) := by
  unfold XDF1723_6 XDF1723_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_7 : Q.Le XDF1723_7 (LwS gDF1723 (UDF1723.drop 1751) (LDF1723.drop 1751) (ADF1723.drop 1751) 1751 250 XDF1723_6) := by
  unfold XDF1723_7 XDF1723_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_8 : Q.Le XDF1723_8 (LwS gDF1723 (UDF1723.drop 2001) (LDF1723.drop 2001) (ADF1723.drop 2001) 2001 250 XDF1723_7) := by
  unfold XDF1723_8 XDF1723_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_9 : Q.Le XDF1723_9 (LwS gDF1723 (UDF1723.drop 2251) (LDF1723.drop 2251) (ADF1723.drop 2251) 2251 250 XDF1723_8) := by
  unfold XDF1723_9 XDF1723_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_10 : Q.Le XDF1723_10 (LwS gDF1723 (UDF1723.drop 2501) (LDF1723.drop 2501) (ADF1723.drop 2501) 2501 250 XDF1723_9) := by
  unfold XDF1723_10 XDF1723_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_11 : Q.Le XDF1723_11 (LwS gDF1723 (UDF1723.drop 2751) (LDF1723.drop 2751) (ADF1723.drop 2751) 2751 250 XDF1723_10) := by
  unfold XDF1723_11 XDF1723_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_12 : Q.Le XDF1723_12 (LwS gDF1723 (UDF1723.drop 3001) (LDF1723.drop 3001) (ADF1723.drop 3001) 3001 250 XDF1723_11) := by
  unfold XDF1723_12 XDF1723_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_13 : Q.Le XDF1723_13 (LwS gDF1723 (UDF1723.drop 3251) (LDF1723.drop 3251) (ADF1723.drop 3251) 3251 250 XDF1723_12) := by
  unfold XDF1723_13 XDF1723_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_14 : Q.Le XDF1723_14 (LwS gDF1723 (UDF1723.drop 3501) (LDF1723.drop 3501) (ADF1723.drop 3501) 3501 250 XDF1723_13) := by
  unfold XDF1723_14 XDF1723_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_15 : Q.Le XDF1723_15 (LwS gDF1723 (UDF1723.drop 3751) (LDF1723.drop 3751) (ADF1723.drop 3751) 3751 250 XDF1723_14) := by
  unfold XDF1723_15 XDF1723_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_16 : Q.Le XDF1723_16 (LwS gDF1723 (UDF1723.drop 4001) (LDF1723.drop 4001) (ADF1723.drop 4001) 4001 250 XDF1723_15) := by
  unfold XDF1723_16 XDF1723_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_17 : Q.Le XDF1723_17 (LwS gDF1723 (UDF1723.drop 4251) (LDF1723.drop 4251) (ADF1723.drop 4251) 4251 250 XDF1723_16) := by
  unfold XDF1723_17 XDF1723_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_18 : Q.Le XDF1723_18 (LwS gDF1723 (UDF1723.drop 4501) (LDF1723.drop 4501) (ADF1723.drop 4501) 4501 250 XDF1723_17) := by
  unfold XDF1723_18 XDF1723_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_19 : Q.Le XDF1723_19 (LwS gDF1723 (UDF1723.drop 4751) (LDF1723.drop 4751) (ADF1723.drop 4751) 4751 250 XDF1723_18) := by
  unfold XDF1723_19 XDF1723_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_20 : Q.Le XDF1723_20 (LwS gDF1723 (UDF1723.drop 5001) (LDF1723.drop 5001) (ADF1723.drop 5001) 5001 250 XDF1723_19) := by
  unfold XDF1723_20 XDF1723_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_21 : Q.Le XDF1723_21 (LwS gDF1723 (UDF1723.drop 5251) (LDF1723.drop 5251) (ADF1723.drop 5251) 5251 250 XDF1723_20) := by
  unfold XDF1723_21 XDF1723_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_22 : Q.Le XDF1723_22 (LwS gDF1723 (UDF1723.drop 5501) (LDF1723.drop 5501) (ADF1723.drop 5501) 5501 250 XDF1723_21) := by
  unfold XDF1723_22 XDF1723_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_23 : Q.Le XDF1723_23 (LwS gDF1723 (UDF1723.drop 5751) (LDF1723.drop 5751) (ADF1723.drop 5751) 5751 250 XDF1723_22) := by
  unfold XDF1723_23 XDF1723_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_24 : Q.Le XDF1723_24 (LwS gDF1723 (UDF1723.drop 6001) (LDF1723.drop 6001) (ADF1723.drop 6001) 6001 250 XDF1723_23) := by
  unfold XDF1723_24 XDF1723_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_25 : Q.Le XDF1723_25 (LwS gDF1723 (UDF1723.drop 6251) (LDF1723.drop 6251) (ADF1723.drop 6251) 6251 250 XDF1723_24) := by
  unfold XDF1723_25 XDF1723_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_26 : Q.Le XDF1723_26 (LwS gDF1723 (UDF1723.drop 6501) (LDF1723.drop 6501) (ADF1723.drop 6501) 6501 250 XDF1723_25) := by
  unfold XDF1723_26 XDF1723_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_27 : Q.Le XDF1723_27 (LwS gDF1723 (UDF1723.drop 6751) (LDF1723.drop 6751) (ADF1723.drop 6751) 6751 250 XDF1723_26) := by
  unfold XDF1723_27 XDF1723_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_28 : Q.Le XDF1723_28 (LwS gDF1723 (UDF1723.drop 7001) (LDF1723.drop 7001) (ADF1723.drop 7001) 7001 250 XDF1723_27) := by
  unfold XDF1723_28 XDF1723_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_29 : Q.Le XDF1723_29 (LwS gDF1723 (UDF1723.drop 7251) (LDF1723.drop 7251) (ADF1723.drop 7251) 7251 250 XDF1723_28) := by
  unfold XDF1723_29 XDF1723_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_30 : Q.Le XDF1723_30 (LwS gDF1723 (UDF1723.drop 7501) (LDF1723.drop 7501) (ADF1723.drop 7501) 7501 250 XDF1723_29) := by
  unfold XDF1723_30 XDF1723_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_31 : Q.Le XDF1723_31 (LwS gDF1723 (UDF1723.drop 7751) (LDF1723.drop 7751) (ADF1723.drop 7751) 7751 250 XDF1723_30) := by
  unfold XDF1723_31 XDF1723_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_32 : Q.Le XDF1723_32 (LwS gDF1723 (UDF1723.drop 8001) (LDF1723.drop 8001) (ADF1723.drop 8001) 8001 250 XDF1723_31) := by
  unfold XDF1723_32 XDF1723_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_33 : Q.Le XDF1723_33 (LwS gDF1723 (UDF1723.drop 8251) (LDF1723.drop 8251) (ADF1723.drop 8251) 8251 250 XDF1723_32) := by
  unfold XDF1723_33 XDF1723_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_34 : Q.Le XDF1723_34 (LwS gDF1723 (UDF1723.drop 8501) (LDF1723.drop 8501) (ADF1723.drop 8501) 8501 250 XDF1723_33) := by
  unfold XDF1723_34 XDF1723_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_35 : Q.Le XDF1723_35 (LwS gDF1723 (UDF1723.drop 8751) (LDF1723.drop 8751) (ADF1723.drop 8751) 8751 250 XDF1723_34) := by
  unfold XDF1723_35 XDF1723_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_36 : Q.Le XDF1723_36 (LwS gDF1723 (UDF1723.drop 9001) (LDF1723.drop 9001) (ADF1723.drop 9001) 9001 250 XDF1723_35) := by
  unfold XDF1723_36 XDF1723_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_37 : Q.Le XDF1723_37 (LwS gDF1723 (UDF1723.drop 9251) (LDF1723.drop 9251) (ADF1723.drop 9251) 9251 250 XDF1723_36) := by
  unfold XDF1723_37 XDF1723_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_38 : Q.Le XDF1723_38 (LwS gDF1723 (UDF1723.drop 9501) (LDF1723.drop 9501) (ADF1723.drop 9501) 9501 250 XDF1723_37) := by
  unfold XDF1723_38 XDF1723_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_39 : Q.Le XDF1723_39 (LwS gDF1723 (UDF1723.drop 9751) (LDF1723.drop 9751) (ADF1723.drop 9751) 9751 250 XDF1723_38) := by
  unfold XDF1723_39 XDF1723_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_40 : Q.Le XDF1723_40 (LwS gDF1723 (UDF1723.drop 10001) (LDF1723.drop 10001) (ADF1723.drop 10001) 10001 250 XDF1723_39) := by
  unfold XDF1723_40 XDF1723_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_41 : Q.Le XDF1723_41 (LwS gDF1723 (UDF1723.drop 10251) (LDF1723.drop 10251) (ADF1723.drop 10251) 10251 250 XDF1723_40) := by
  unfold XDF1723_41 XDF1723_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1723_42 : Q.Le XDF1723_42 (LwS gDF1723 (UDF1723.drop 10501) (LDF1723.drop 10501) (ADF1723.drop 10501) 10501 243 XDF1723_41) := by
  unfold XDF1723_42 XDF1723_41; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
