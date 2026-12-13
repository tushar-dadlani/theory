/-
  TDLean.Millennium.BSDCubeDerF1871e -- kernel checks `htbDF1871_5` … `lwFDF1871_46` of `BSDCubeDerF1871` (generated; see `BSDCubeDerF1871`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1871a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1871_5 : ∀ i, i < 1667 → TbOKF (4 * (-23629327 : ℤ) + 1) trDF1871 stDF1871 pdDF1871 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1871_0 : Q.Le XDF1871_0 (LwE gDF1871 UDF1871 LDF1871 ADF1871 250) := by unfold XDF1871_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_1 : Q.Le XDF1871_1 (LwS gDF1871 (UDF1871.drop 251) (LDF1871.drop 251) (ADF1871.drop 251) 251 250 XDF1871_0) := by
  unfold XDF1871_1 XDF1871_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_2 : Q.Le XDF1871_2 (LwS gDF1871 (UDF1871.drop 501) (LDF1871.drop 501) (ADF1871.drop 501) 501 250 XDF1871_1) := by
  unfold XDF1871_2 XDF1871_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_3 : Q.Le XDF1871_3 (LwS gDF1871 (UDF1871.drop 751) (LDF1871.drop 751) (ADF1871.drop 751) 751 250 XDF1871_2) := by
  unfold XDF1871_3 XDF1871_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_4 : Q.Le XDF1871_4 (LwS gDF1871 (UDF1871.drop 1001) (LDF1871.drop 1001) (ADF1871.drop 1001) 1001 250 XDF1871_3) := by
  unfold XDF1871_4 XDF1871_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_5 : Q.Le XDF1871_5 (LwS gDF1871 (UDF1871.drop 1251) (LDF1871.drop 1251) (ADF1871.drop 1251) 1251 250 XDF1871_4) := by
  unfold XDF1871_5 XDF1871_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_6 : Q.Le XDF1871_6 (LwS gDF1871 (UDF1871.drop 1501) (LDF1871.drop 1501) (ADF1871.drop 1501) 1501 250 XDF1871_5) := by
  unfold XDF1871_6 XDF1871_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_7 : Q.Le XDF1871_7 (LwS gDF1871 (UDF1871.drop 1751) (LDF1871.drop 1751) (ADF1871.drop 1751) 1751 250 XDF1871_6) := by
  unfold XDF1871_7 XDF1871_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_8 : Q.Le XDF1871_8 (LwS gDF1871 (UDF1871.drop 2001) (LDF1871.drop 2001) (ADF1871.drop 2001) 2001 250 XDF1871_7) := by
  unfold XDF1871_8 XDF1871_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_9 : Q.Le XDF1871_9 (LwS gDF1871 (UDF1871.drop 2251) (LDF1871.drop 2251) (ADF1871.drop 2251) 2251 250 XDF1871_8) := by
  unfold XDF1871_9 XDF1871_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_10 : Q.Le XDF1871_10 (LwS gDF1871 (UDF1871.drop 2501) (LDF1871.drop 2501) (ADF1871.drop 2501) 2501 250 XDF1871_9) := by
  unfold XDF1871_10 XDF1871_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_11 : Q.Le XDF1871_11 (LwS gDF1871 (UDF1871.drop 2751) (LDF1871.drop 2751) (ADF1871.drop 2751) 2751 250 XDF1871_10) := by
  unfold XDF1871_11 XDF1871_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_12 : Q.Le XDF1871_12 (LwS gDF1871 (UDF1871.drop 3001) (LDF1871.drop 3001) (ADF1871.drop 3001) 3001 250 XDF1871_11) := by
  unfold XDF1871_12 XDF1871_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_13 : Q.Le XDF1871_13 (LwS gDF1871 (UDF1871.drop 3251) (LDF1871.drop 3251) (ADF1871.drop 3251) 3251 250 XDF1871_12) := by
  unfold XDF1871_13 XDF1871_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_14 : Q.Le XDF1871_14 (LwS gDF1871 (UDF1871.drop 3501) (LDF1871.drop 3501) (ADF1871.drop 3501) 3501 250 XDF1871_13) := by
  unfold XDF1871_14 XDF1871_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_15 : Q.Le XDF1871_15 (LwS gDF1871 (UDF1871.drop 3751) (LDF1871.drop 3751) (ADF1871.drop 3751) 3751 250 XDF1871_14) := by
  unfold XDF1871_15 XDF1871_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_16 : Q.Le XDF1871_16 (LwS gDF1871 (UDF1871.drop 4001) (LDF1871.drop 4001) (ADF1871.drop 4001) 4001 250 XDF1871_15) := by
  unfold XDF1871_16 XDF1871_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_17 : Q.Le XDF1871_17 (LwS gDF1871 (UDF1871.drop 4251) (LDF1871.drop 4251) (ADF1871.drop 4251) 4251 250 XDF1871_16) := by
  unfold XDF1871_17 XDF1871_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_18 : Q.Le XDF1871_18 (LwS gDF1871 (UDF1871.drop 4501) (LDF1871.drop 4501) (ADF1871.drop 4501) 4501 250 XDF1871_17) := by
  unfold XDF1871_18 XDF1871_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_19 : Q.Le XDF1871_19 (LwS gDF1871 (UDF1871.drop 4751) (LDF1871.drop 4751) (ADF1871.drop 4751) 4751 250 XDF1871_18) := by
  unfold XDF1871_19 XDF1871_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_20 : Q.Le XDF1871_20 (LwS gDF1871 (UDF1871.drop 5001) (LDF1871.drop 5001) (ADF1871.drop 5001) 5001 250 XDF1871_19) := by
  unfold XDF1871_20 XDF1871_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_21 : Q.Le XDF1871_21 (LwS gDF1871 (UDF1871.drop 5251) (LDF1871.drop 5251) (ADF1871.drop 5251) 5251 250 XDF1871_20) := by
  unfold XDF1871_21 XDF1871_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_22 : Q.Le XDF1871_22 (LwS gDF1871 (UDF1871.drop 5501) (LDF1871.drop 5501) (ADF1871.drop 5501) 5501 250 XDF1871_21) := by
  unfold XDF1871_22 XDF1871_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_23 : Q.Le XDF1871_23 (LwS gDF1871 (UDF1871.drop 5751) (LDF1871.drop 5751) (ADF1871.drop 5751) 5751 250 XDF1871_22) := by
  unfold XDF1871_23 XDF1871_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_24 : Q.Le XDF1871_24 (LwS gDF1871 (UDF1871.drop 6001) (LDF1871.drop 6001) (ADF1871.drop 6001) 6001 250 XDF1871_23) := by
  unfold XDF1871_24 XDF1871_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_25 : Q.Le XDF1871_25 (LwS gDF1871 (UDF1871.drop 6251) (LDF1871.drop 6251) (ADF1871.drop 6251) 6251 250 XDF1871_24) := by
  unfold XDF1871_25 XDF1871_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_26 : Q.Le XDF1871_26 (LwS gDF1871 (UDF1871.drop 6501) (LDF1871.drop 6501) (ADF1871.drop 6501) 6501 250 XDF1871_25) := by
  unfold XDF1871_26 XDF1871_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_27 : Q.Le XDF1871_27 (LwS gDF1871 (UDF1871.drop 6751) (LDF1871.drop 6751) (ADF1871.drop 6751) 6751 250 XDF1871_26) := by
  unfold XDF1871_27 XDF1871_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_28 : Q.Le XDF1871_28 (LwS gDF1871 (UDF1871.drop 7001) (LDF1871.drop 7001) (ADF1871.drop 7001) 7001 250 XDF1871_27) := by
  unfold XDF1871_28 XDF1871_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_29 : Q.Le XDF1871_29 (LwS gDF1871 (UDF1871.drop 7251) (LDF1871.drop 7251) (ADF1871.drop 7251) 7251 250 XDF1871_28) := by
  unfold XDF1871_29 XDF1871_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_30 : Q.Le XDF1871_30 (LwS gDF1871 (UDF1871.drop 7501) (LDF1871.drop 7501) (ADF1871.drop 7501) 7501 250 XDF1871_29) := by
  unfold XDF1871_30 XDF1871_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_31 : Q.Le XDF1871_31 (LwS gDF1871 (UDF1871.drop 7751) (LDF1871.drop 7751) (ADF1871.drop 7751) 7751 250 XDF1871_30) := by
  unfold XDF1871_31 XDF1871_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_32 : Q.Le XDF1871_32 (LwS gDF1871 (UDF1871.drop 8001) (LDF1871.drop 8001) (ADF1871.drop 8001) 8001 250 XDF1871_31) := by
  unfold XDF1871_32 XDF1871_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_33 : Q.Le XDF1871_33 (LwS gDF1871 (UDF1871.drop 8251) (LDF1871.drop 8251) (ADF1871.drop 8251) 8251 250 XDF1871_32) := by
  unfold XDF1871_33 XDF1871_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_34 : Q.Le XDF1871_34 (LwS gDF1871 (UDF1871.drop 8501) (LDF1871.drop 8501) (ADF1871.drop 8501) 8501 250 XDF1871_33) := by
  unfold XDF1871_34 XDF1871_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_35 : Q.Le XDF1871_35 (LwS gDF1871 (UDF1871.drop 8751) (LDF1871.drop 8751) (ADF1871.drop 8751) 8751 250 XDF1871_34) := by
  unfold XDF1871_35 XDF1871_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_36 : Q.Le XDF1871_36 (LwS gDF1871 (UDF1871.drop 9001) (LDF1871.drop 9001) (ADF1871.drop 9001) 9001 250 XDF1871_35) := by
  unfold XDF1871_36 XDF1871_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_37 : Q.Le XDF1871_37 (LwS gDF1871 (UDF1871.drop 9251) (LDF1871.drop 9251) (ADF1871.drop 9251) 9251 250 XDF1871_36) := by
  unfold XDF1871_37 XDF1871_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_38 : Q.Le XDF1871_38 (LwS gDF1871 (UDF1871.drop 9501) (LDF1871.drop 9501) (ADF1871.drop 9501) 9501 250 XDF1871_37) := by
  unfold XDF1871_38 XDF1871_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_39 : Q.Le XDF1871_39 (LwS gDF1871 (UDF1871.drop 9751) (LDF1871.drop 9751) (ADF1871.drop 9751) 9751 250 XDF1871_38) := by
  unfold XDF1871_39 XDF1871_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_40 : Q.Le XDF1871_40 (LwS gDF1871 (UDF1871.drop 10001) (LDF1871.drop 10001) (ADF1871.drop 10001) 10001 250 XDF1871_39) := by
  unfold XDF1871_40 XDF1871_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_41 : Q.Le XDF1871_41 (LwS gDF1871 (UDF1871.drop 10251) (LDF1871.drop 10251) (ADF1871.drop 10251) 10251 250 XDF1871_40) := by
  unfold XDF1871_41 XDF1871_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_42 : Q.Le XDF1871_42 (LwS gDF1871 (UDF1871.drop 10501) (LDF1871.drop 10501) (ADF1871.drop 10501) 10501 250 XDF1871_41) := by
  unfold XDF1871_42 XDF1871_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_43 : Q.Le XDF1871_43 (LwS gDF1871 (UDF1871.drop 10751) (LDF1871.drop 10751) (ADF1871.drop 10751) 10751 250 XDF1871_42) := by
  unfold XDF1871_43 XDF1871_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_44 : Q.Le XDF1871_44 (LwS gDF1871 (UDF1871.drop 11001) (LDF1871.drop 11001) (ADF1871.drop 11001) 11001 250 XDF1871_43) := by
  unfold XDF1871_44 XDF1871_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_45 : Q.Le XDF1871_45 (LwS gDF1871 (UDF1871.drop 11251) (LDF1871.drop 11251) (ADF1871.drop 11251) 11251 250 XDF1871_44) := by
  unfold XDF1871_45 XDF1871_44; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1871_46 : Q.Le XDF1871_46 (LwS gDF1871 (UDF1871.drop 11501) (LDF1871.drop 11501) (ADF1871.drop 11501) 11501 166 XDF1871_45) := by
  unfold XDF1871_46 XDF1871_45; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
