/-
  TDLean.Millennium.BSDCubeDerF1831d -- kernel checks `htbDF1831_2` … `lwFDF1831_41` of `BSDCubeDerF1831` (generated; see `BSDCubeDerF1831`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1831a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1831_2 : ∀ i, i < 2000 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1831_3 : ∀ i, i < 2000 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1831_4 : ∀ i, i < 2000 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1831_5 : ∀ i, i < 466 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1831_0 : Q.Le XDF1831_0 (LwE gDF1831 UDF1831 LDF1831 ADF1831 250) := by unfold XDF1831_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_1 : Q.Le XDF1831_1 (LwS gDF1831 (UDF1831.drop 251) (LDF1831.drop 251) (ADF1831.drop 251) 251 250 XDF1831_0) := by
  unfold XDF1831_1 XDF1831_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_2 : Q.Le XDF1831_2 (LwS gDF1831 (UDF1831.drop 501) (LDF1831.drop 501) (ADF1831.drop 501) 501 250 XDF1831_1) := by
  unfold XDF1831_2 XDF1831_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_3 : Q.Le XDF1831_3 (LwS gDF1831 (UDF1831.drop 751) (LDF1831.drop 751) (ADF1831.drop 751) 751 250 XDF1831_2) := by
  unfold XDF1831_3 XDF1831_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_4 : Q.Le XDF1831_4 (LwS gDF1831 (UDF1831.drop 1001) (LDF1831.drop 1001) (ADF1831.drop 1001) 1001 250 XDF1831_3) := by
  unfold XDF1831_4 XDF1831_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_5 : Q.Le XDF1831_5 (LwS gDF1831 (UDF1831.drop 1251) (LDF1831.drop 1251) (ADF1831.drop 1251) 1251 250 XDF1831_4) := by
  unfold XDF1831_5 XDF1831_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_6 : Q.Le XDF1831_6 (LwS gDF1831 (UDF1831.drop 1501) (LDF1831.drop 1501) (ADF1831.drop 1501) 1501 250 XDF1831_5) := by
  unfold XDF1831_6 XDF1831_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_7 : Q.Le XDF1831_7 (LwS gDF1831 (UDF1831.drop 1751) (LDF1831.drop 1751) (ADF1831.drop 1751) 1751 250 XDF1831_6) := by
  unfold XDF1831_7 XDF1831_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_8 : Q.Le XDF1831_8 (LwS gDF1831 (UDF1831.drop 2001) (LDF1831.drop 2001) (ADF1831.drop 2001) 2001 250 XDF1831_7) := by
  unfold XDF1831_8 XDF1831_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_9 : Q.Le XDF1831_9 (LwS gDF1831 (UDF1831.drop 2251) (LDF1831.drop 2251) (ADF1831.drop 2251) 2251 250 XDF1831_8) := by
  unfold XDF1831_9 XDF1831_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_10 : Q.Le XDF1831_10 (LwS gDF1831 (UDF1831.drop 2501) (LDF1831.drop 2501) (ADF1831.drop 2501) 2501 250 XDF1831_9) := by
  unfold XDF1831_10 XDF1831_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_11 : Q.Le XDF1831_11 (LwS gDF1831 (UDF1831.drop 2751) (LDF1831.drop 2751) (ADF1831.drop 2751) 2751 250 XDF1831_10) := by
  unfold XDF1831_11 XDF1831_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_12 : Q.Le XDF1831_12 (LwS gDF1831 (UDF1831.drop 3001) (LDF1831.drop 3001) (ADF1831.drop 3001) 3001 250 XDF1831_11) := by
  unfold XDF1831_12 XDF1831_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_13 : Q.Le XDF1831_13 (LwS gDF1831 (UDF1831.drop 3251) (LDF1831.drop 3251) (ADF1831.drop 3251) 3251 250 XDF1831_12) := by
  unfold XDF1831_13 XDF1831_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_14 : Q.Le XDF1831_14 (LwS gDF1831 (UDF1831.drop 3501) (LDF1831.drop 3501) (ADF1831.drop 3501) 3501 250 XDF1831_13) := by
  unfold XDF1831_14 XDF1831_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_15 : Q.Le XDF1831_15 (LwS gDF1831 (UDF1831.drop 3751) (LDF1831.drop 3751) (ADF1831.drop 3751) 3751 250 XDF1831_14) := by
  unfold XDF1831_15 XDF1831_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_16 : Q.Le XDF1831_16 (LwS gDF1831 (UDF1831.drop 4001) (LDF1831.drop 4001) (ADF1831.drop 4001) 4001 250 XDF1831_15) := by
  unfold XDF1831_16 XDF1831_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_17 : Q.Le XDF1831_17 (LwS gDF1831 (UDF1831.drop 4251) (LDF1831.drop 4251) (ADF1831.drop 4251) 4251 250 XDF1831_16) := by
  unfold XDF1831_17 XDF1831_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_18 : Q.Le XDF1831_18 (LwS gDF1831 (UDF1831.drop 4501) (LDF1831.drop 4501) (ADF1831.drop 4501) 4501 250 XDF1831_17) := by
  unfold XDF1831_18 XDF1831_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_19 : Q.Le XDF1831_19 (LwS gDF1831 (UDF1831.drop 4751) (LDF1831.drop 4751) (ADF1831.drop 4751) 4751 250 XDF1831_18) := by
  unfold XDF1831_19 XDF1831_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_20 : Q.Le XDF1831_20 (LwS gDF1831 (UDF1831.drop 5001) (LDF1831.drop 5001) (ADF1831.drop 5001) 5001 250 XDF1831_19) := by
  unfold XDF1831_20 XDF1831_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_21 : Q.Le XDF1831_21 (LwS gDF1831 (UDF1831.drop 5251) (LDF1831.drop 5251) (ADF1831.drop 5251) 5251 250 XDF1831_20) := by
  unfold XDF1831_21 XDF1831_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_22 : Q.Le XDF1831_22 (LwS gDF1831 (UDF1831.drop 5501) (LDF1831.drop 5501) (ADF1831.drop 5501) 5501 250 XDF1831_21) := by
  unfold XDF1831_22 XDF1831_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_23 : Q.Le XDF1831_23 (LwS gDF1831 (UDF1831.drop 5751) (LDF1831.drop 5751) (ADF1831.drop 5751) 5751 250 XDF1831_22) := by
  unfold XDF1831_23 XDF1831_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_24 : Q.Le XDF1831_24 (LwS gDF1831 (UDF1831.drop 6001) (LDF1831.drop 6001) (ADF1831.drop 6001) 6001 250 XDF1831_23) := by
  unfold XDF1831_24 XDF1831_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_25 : Q.Le XDF1831_25 (LwS gDF1831 (UDF1831.drop 6251) (LDF1831.drop 6251) (ADF1831.drop 6251) 6251 250 XDF1831_24) := by
  unfold XDF1831_25 XDF1831_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_26 : Q.Le XDF1831_26 (LwS gDF1831 (UDF1831.drop 6501) (LDF1831.drop 6501) (ADF1831.drop 6501) 6501 250 XDF1831_25) := by
  unfold XDF1831_26 XDF1831_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_27 : Q.Le XDF1831_27 (LwS gDF1831 (UDF1831.drop 6751) (LDF1831.drop 6751) (ADF1831.drop 6751) 6751 250 XDF1831_26) := by
  unfold XDF1831_27 XDF1831_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_28 : Q.Le XDF1831_28 (LwS gDF1831 (UDF1831.drop 7001) (LDF1831.drop 7001) (ADF1831.drop 7001) 7001 250 XDF1831_27) := by
  unfold XDF1831_28 XDF1831_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_29 : Q.Le XDF1831_29 (LwS gDF1831 (UDF1831.drop 7251) (LDF1831.drop 7251) (ADF1831.drop 7251) 7251 250 XDF1831_28) := by
  unfold XDF1831_29 XDF1831_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_30 : Q.Le XDF1831_30 (LwS gDF1831 (UDF1831.drop 7501) (LDF1831.drop 7501) (ADF1831.drop 7501) 7501 250 XDF1831_29) := by
  unfold XDF1831_30 XDF1831_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_31 : Q.Le XDF1831_31 (LwS gDF1831 (UDF1831.drop 7751) (LDF1831.drop 7751) (ADF1831.drop 7751) 7751 250 XDF1831_30) := by
  unfold XDF1831_31 XDF1831_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_32 : Q.Le XDF1831_32 (LwS gDF1831 (UDF1831.drop 8001) (LDF1831.drop 8001) (ADF1831.drop 8001) 8001 250 XDF1831_31) := by
  unfold XDF1831_32 XDF1831_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_33 : Q.Le XDF1831_33 (LwS gDF1831 (UDF1831.drop 8251) (LDF1831.drop 8251) (ADF1831.drop 8251) 8251 250 XDF1831_32) := by
  unfold XDF1831_33 XDF1831_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_34 : Q.Le XDF1831_34 (LwS gDF1831 (UDF1831.drop 8501) (LDF1831.drop 8501) (ADF1831.drop 8501) 8501 250 XDF1831_33) := by
  unfold XDF1831_34 XDF1831_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_35 : Q.Le XDF1831_35 (LwS gDF1831 (UDF1831.drop 8751) (LDF1831.drop 8751) (ADF1831.drop 8751) 8751 250 XDF1831_34) := by
  unfold XDF1831_35 XDF1831_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_36 : Q.Le XDF1831_36 (LwS gDF1831 (UDF1831.drop 9001) (LDF1831.drop 9001) (ADF1831.drop 9001) 9001 250 XDF1831_35) := by
  unfold XDF1831_36 XDF1831_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_37 : Q.Le XDF1831_37 (LwS gDF1831 (UDF1831.drop 9251) (LDF1831.drop 9251) (ADF1831.drop 9251) 9251 250 XDF1831_36) := by
  unfold XDF1831_37 XDF1831_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_38 : Q.Le XDF1831_38 (LwS gDF1831 (UDF1831.drop 9501) (LDF1831.drop 9501) (ADF1831.drop 9501) 9501 250 XDF1831_37) := by
  unfold XDF1831_38 XDF1831_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_39 : Q.Le XDF1831_39 (LwS gDF1831 (UDF1831.drop 9751) (LDF1831.drop 9751) (ADF1831.drop 9751) 9751 250 XDF1831_38) := by
  unfold XDF1831_39 XDF1831_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_40 : Q.Le XDF1831_40 (LwS gDF1831 (UDF1831.drop 10001) (LDF1831.drop 10001) (ADF1831.drop 10001) 10001 250 XDF1831_39) := by
  unfold XDF1831_40 XDF1831_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1831_41 : Q.Le XDF1831_41 (LwS gDF1831 (UDF1831.drop 10251) (LDF1831.drop 10251) (ADF1831.drop 10251) 10251 215 XDF1831_40) := by
  unfold XDF1831_41 XDF1831_40; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
