/-
  TDLean.Millennium.BSDCubeDerF1993e -- kernel checks `htbDF1993_5` … `lwFDF1993_49` of `BSDCubeDerF1993` (generated; see `BSDCubeDerF1993`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1993a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1993_5 : ∀ i, i < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1993_6 : ∀ i, i < 428 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (12000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1993_0 : Q.Le XDF1993_0 (LwE gDF1993 UDF1993 LDF1993 ADF1993 250) := by unfold XDF1993_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_1 : Q.Le XDF1993_1 (LwS gDF1993 (UDF1993.drop 251) (LDF1993.drop 251) (ADF1993.drop 251) 251 250 XDF1993_0) := by
  unfold XDF1993_1 XDF1993_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_2 : Q.Le XDF1993_2 (LwS gDF1993 (UDF1993.drop 501) (LDF1993.drop 501) (ADF1993.drop 501) 501 250 XDF1993_1) := by
  unfold XDF1993_2 XDF1993_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_3 : Q.Le XDF1993_3 (LwS gDF1993 (UDF1993.drop 751) (LDF1993.drop 751) (ADF1993.drop 751) 751 250 XDF1993_2) := by
  unfold XDF1993_3 XDF1993_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_4 : Q.Le XDF1993_4 (LwS gDF1993 (UDF1993.drop 1001) (LDF1993.drop 1001) (ADF1993.drop 1001) 1001 250 XDF1993_3) := by
  unfold XDF1993_4 XDF1993_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_5 : Q.Le XDF1993_5 (LwS gDF1993 (UDF1993.drop 1251) (LDF1993.drop 1251) (ADF1993.drop 1251) 1251 250 XDF1993_4) := by
  unfold XDF1993_5 XDF1993_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_6 : Q.Le XDF1993_6 (LwS gDF1993 (UDF1993.drop 1501) (LDF1993.drop 1501) (ADF1993.drop 1501) 1501 250 XDF1993_5) := by
  unfold XDF1993_6 XDF1993_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_7 : Q.Le XDF1993_7 (LwS gDF1993 (UDF1993.drop 1751) (LDF1993.drop 1751) (ADF1993.drop 1751) 1751 250 XDF1993_6) := by
  unfold XDF1993_7 XDF1993_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_8 : Q.Le XDF1993_8 (LwS gDF1993 (UDF1993.drop 2001) (LDF1993.drop 2001) (ADF1993.drop 2001) 2001 250 XDF1993_7) := by
  unfold XDF1993_8 XDF1993_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_9 : Q.Le XDF1993_9 (LwS gDF1993 (UDF1993.drop 2251) (LDF1993.drop 2251) (ADF1993.drop 2251) 2251 250 XDF1993_8) := by
  unfold XDF1993_9 XDF1993_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_10 : Q.Le XDF1993_10 (LwS gDF1993 (UDF1993.drop 2501) (LDF1993.drop 2501) (ADF1993.drop 2501) 2501 250 XDF1993_9) := by
  unfold XDF1993_10 XDF1993_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_11 : Q.Le XDF1993_11 (LwS gDF1993 (UDF1993.drop 2751) (LDF1993.drop 2751) (ADF1993.drop 2751) 2751 250 XDF1993_10) := by
  unfold XDF1993_11 XDF1993_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_12 : Q.Le XDF1993_12 (LwS gDF1993 (UDF1993.drop 3001) (LDF1993.drop 3001) (ADF1993.drop 3001) 3001 250 XDF1993_11) := by
  unfold XDF1993_12 XDF1993_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_13 : Q.Le XDF1993_13 (LwS gDF1993 (UDF1993.drop 3251) (LDF1993.drop 3251) (ADF1993.drop 3251) 3251 250 XDF1993_12) := by
  unfold XDF1993_13 XDF1993_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_14 : Q.Le XDF1993_14 (LwS gDF1993 (UDF1993.drop 3501) (LDF1993.drop 3501) (ADF1993.drop 3501) 3501 250 XDF1993_13) := by
  unfold XDF1993_14 XDF1993_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_15 : Q.Le XDF1993_15 (LwS gDF1993 (UDF1993.drop 3751) (LDF1993.drop 3751) (ADF1993.drop 3751) 3751 250 XDF1993_14) := by
  unfold XDF1993_15 XDF1993_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_16 : Q.Le XDF1993_16 (LwS gDF1993 (UDF1993.drop 4001) (LDF1993.drop 4001) (ADF1993.drop 4001) 4001 250 XDF1993_15) := by
  unfold XDF1993_16 XDF1993_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_17 : Q.Le XDF1993_17 (LwS gDF1993 (UDF1993.drop 4251) (LDF1993.drop 4251) (ADF1993.drop 4251) 4251 250 XDF1993_16) := by
  unfold XDF1993_17 XDF1993_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_18 : Q.Le XDF1993_18 (LwS gDF1993 (UDF1993.drop 4501) (LDF1993.drop 4501) (ADF1993.drop 4501) 4501 250 XDF1993_17) := by
  unfold XDF1993_18 XDF1993_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_19 : Q.Le XDF1993_19 (LwS gDF1993 (UDF1993.drop 4751) (LDF1993.drop 4751) (ADF1993.drop 4751) 4751 250 XDF1993_18) := by
  unfold XDF1993_19 XDF1993_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_20 : Q.Le XDF1993_20 (LwS gDF1993 (UDF1993.drop 5001) (LDF1993.drop 5001) (ADF1993.drop 5001) 5001 250 XDF1993_19) := by
  unfold XDF1993_20 XDF1993_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_21 : Q.Le XDF1993_21 (LwS gDF1993 (UDF1993.drop 5251) (LDF1993.drop 5251) (ADF1993.drop 5251) 5251 250 XDF1993_20) := by
  unfold XDF1993_21 XDF1993_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_22 : Q.Le XDF1993_22 (LwS gDF1993 (UDF1993.drop 5501) (LDF1993.drop 5501) (ADF1993.drop 5501) 5501 250 XDF1993_21) := by
  unfold XDF1993_22 XDF1993_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_23 : Q.Le XDF1993_23 (LwS gDF1993 (UDF1993.drop 5751) (LDF1993.drop 5751) (ADF1993.drop 5751) 5751 250 XDF1993_22) := by
  unfold XDF1993_23 XDF1993_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_24 : Q.Le XDF1993_24 (LwS gDF1993 (UDF1993.drop 6001) (LDF1993.drop 6001) (ADF1993.drop 6001) 6001 250 XDF1993_23) := by
  unfold XDF1993_24 XDF1993_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_25 : Q.Le XDF1993_25 (LwS gDF1993 (UDF1993.drop 6251) (LDF1993.drop 6251) (ADF1993.drop 6251) 6251 250 XDF1993_24) := by
  unfold XDF1993_25 XDF1993_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_26 : Q.Le XDF1993_26 (LwS gDF1993 (UDF1993.drop 6501) (LDF1993.drop 6501) (ADF1993.drop 6501) 6501 250 XDF1993_25) := by
  unfold XDF1993_26 XDF1993_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_27 : Q.Le XDF1993_27 (LwS gDF1993 (UDF1993.drop 6751) (LDF1993.drop 6751) (ADF1993.drop 6751) 6751 250 XDF1993_26) := by
  unfold XDF1993_27 XDF1993_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_28 : Q.Le XDF1993_28 (LwS gDF1993 (UDF1993.drop 7001) (LDF1993.drop 7001) (ADF1993.drop 7001) 7001 250 XDF1993_27) := by
  unfold XDF1993_28 XDF1993_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_29 : Q.Le XDF1993_29 (LwS gDF1993 (UDF1993.drop 7251) (LDF1993.drop 7251) (ADF1993.drop 7251) 7251 250 XDF1993_28) := by
  unfold XDF1993_29 XDF1993_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_30 : Q.Le XDF1993_30 (LwS gDF1993 (UDF1993.drop 7501) (LDF1993.drop 7501) (ADF1993.drop 7501) 7501 250 XDF1993_29) := by
  unfold XDF1993_30 XDF1993_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_31 : Q.Le XDF1993_31 (LwS gDF1993 (UDF1993.drop 7751) (LDF1993.drop 7751) (ADF1993.drop 7751) 7751 250 XDF1993_30) := by
  unfold XDF1993_31 XDF1993_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_32 : Q.Le XDF1993_32 (LwS gDF1993 (UDF1993.drop 8001) (LDF1993.drop 8001) (ADF1993.drop 8001) 8001 250 XDF1993_31) := by
  unfold XDF1993_32 XDF1993_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_33 : Q.Le XDF1993_33 (LwS gDF1993 (UDF1993.drop 8251) (LDF1993.drop 8251) (ADF1993.drop 8251) 8251 250 XDF1993_32) := by
  unfold XDF1993_33 XDF1993_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_34 : Q.Le XDF1993_34 (LwS gDF1993 (UDF1993.drop 8501) (LDF1993.drop 8501) (ADF1993.drop 8501) 8501 250 XDF1993_33) := by
  unfold XDF1993_34 XDF1993_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_35 : Q.Le XDF1993_35 (LwS gDF1993 (UDF1993.drop 8751) (LDF1993.drop 8751) (ADF1993.drop 8751) 8751 250 XDF1993_34) := by
  unfold XDF1993_35 XDF1993_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_36 : Q.Le XDF1993_36 (LwS gDF1993 (UDF1993.drop 9001) (LDF1993.drop 9001) (ADF1993.drop 9001) 9001 250 XDF1993_35) := by
  unfold XDF1993_36 XDF1993_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_37 : Q.Le XDF1993_37 (LwS gDF1993 (UDF1993.drop 9251) (LDF1993.drop 9251) (ADF1993.drop 9251) 9251 250 XDF1993_36) := by
  unfold XDF1993_37 XDF1993_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_38 : Q.Le XDF1993_38 (LwS gDF1993 (UDF1993.drop 9501) (LDF1993.drop 9501) (ADF1993.drop 9501) 9501 250 XDF1993_37) := by
  unfold XDF1993_38 XDF1993_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_39 : Q.Le XDF1993_39 (LwS gDF1993 (UDF1993.drop 9751) (LDF1993.drop 9751) (ADF1993.drop 9751) 9751 250 XDF1993_38) := by
  unfold XDF1993_39 XDF1993_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_40 : Q.Le XDF1993_40 (LwS gDF1993 (UDF1993.drop 10001) (LDF1993.drop 10001) (ADF1993.drop 10001) 10001 250 XDF1993_39) := by
  unfold XDF1993_40 XDF1993_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_41 : Q.Le XDF1993_41 (LwS gDF1993 (UDF1993.drop 10251) (LDF1993.drop 10251) (ADF1993.drop 10251) 10251 250 XDF1993_40) := by
  unfold XDF1993_41 XDF1993_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_42 : Q.Le XDF1993_42 (LwS gDF1993 (UDF1993.drop 10501) (LDF1993.drop 10501) (ADF1993.drop 10501) 10501 250 XDF1993_41) := by
  unfold XDF1993_42 XDF1993_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_43 : Q.Le XDF1993_43 (LwS gDF1993 (UDF1993.drop 10751) (LDF1993.drop 10751) (ADF1993.drop 10751) 10751 250 XDF1993_42) := by
  unfold XDF1993_43 XDF1993_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_44 : Q.Le XDF1993_44 (LwS gDF1993 (UDF1993.drop 11001) (LDF1993.drop 11001) (ADF1993.drop 11001) 11001 250 XDF1993_43) := by
  unfold XDF1993_44 XDF1993_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_45 : Q.Le XDF1993_45 (LwS gDF1993 (UDF1993.drop 11251) (LDF1993.drop 11251) (ADF1993.drop 11251) 11251 250 XDF1993_44) := by
  unfold XDF1993_45 XDF1993_44; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_46 : Q.Le XDF1993_46 (LwS gDF1993 (UDF1993.drop 11501) (LDF1993.drop 11501) (ADF1993.drop 11501) 11501 250 XDF1993_45) := by
  unfold XDF1993_46 XDF1993_45; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_47 : Q.Le XDF1993_47 (LwS gDF1993 (UDF1993.drop 11751) (LDF1993.drop 11751) (ADF1993.drop 11751) 11751 250 XDF1993_46) := by
  unfold XDF1993_47 XDF1993_46; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_48 : Q.Le XDF1993_48 (LwS gDF1993 (UDF1993.drop 12001) (LDF1993.drop 12001) (ADF1993.drop 12001) 12001 250 XDF1993_47) := by
  unfold XDF1993_48 XDF1993_47; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1993_49 : Q.Le XDF1993_49 (LwS gDF1993 (UDF1993.drop 12251) (LDF1993.drop 12251) (ADF1993.drop 12251) 12251 177 XDF1993_48) := by
  unfold XDF1993_49 XDF1993_48; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
