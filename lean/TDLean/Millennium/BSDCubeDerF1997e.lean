/-
  TDLean.Millennium.BSDCubeDerF1997e -- kernel checks `lwDF1997_0` … `lwFDF1997_45` of `BSDCubeDerF1997` (generated; see `BSDCubeDerF1997`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1997a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwDF1997_0 : Q.Le XDF1997_0 (LwE gDF1997 UDF1997 LDF1997 ADF1997 250) := by unfold XDF1997_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_1 : Q.Le XDF1997_1 (LwS gDF1997 (UDF1997.drop 251) (LDF1997.drop 251) (ADF1997.drop 251) 251 250 XDF1997_0) := by
  unfold XDF1997_1 XDF1997_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_2 : Q.Le XDF1997_2 (LwS gDF1997 (UDF1997.drop 501) (LDF1997.drop 501) (ADF1997.drop 501) 501 250 XDF1997_1) := by
  unfold XDF1997_2 XDF1997_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_3 : Q.Le XDF1997_3 (LwS gDF1997 (UDF1997.drop 751) (LDF1997.drop 751) (ADF1997.drop 751) 751 250 XDF1997_2) := by
  unfold XDF1997_3 XDF1997_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_4 : Q.Le XDF1997_4 (LwS gDF1997 (UDF1997.drop 1001) (LDF1997.drop 1001) (ADF1997.drop 1001) 1001 250 XDF1997_3) := by
  unfold XDF1997_4 XDF1997_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_5 : Q.Le XDF1997_5 (LwS gDF1997 (UDF1997.drop 1251) (LDF1997.drop 1251) (ADF1997.drop 1251) 1251 250 XDF1997_4) := by
  unfold XDF1997_5 XDF1997_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_6 : Q.Le XDF1997_6 (LwS gDF1997 (UDF1997.drop 1501) (LDF1997.drop 1501) (ADF1997.drop 1501) 1501 250 XDF1997_5) := by
  unfold XDF1997_6 XDF1997_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_7 : Q.Le XDF1997_7 (LwS gDF1997 (UDF1997.drop 1751) (LDF1997.drop 1751) (ADF1997.drop 1751) 1751 250 XDF1997_6) := by
  unfold XDF1997_7 XDF1997_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_8 : Q.Le XDF1997_8 (LwS gDF1997 (UDF1997.drop 2001) (LDF1997.drop 2001) (ADF1997.drop 2001) 2001 250 XDF1997_7) := by
  unfold XDF1997_8 XDF1997_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_9 : Q.Le XDF1997_9 (LwS gDF1997 (UDF1997.drop 2251) (LDF1997.drop 2251) (ADF1997.drop 2251) 2251 250 XDF1997_8) := by
  unfold XDF1997_9 XDF1997_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_10 : Q.Le XDF1997_10 (LwS gDF1997 (UDF1997.drop 2501) (LDF1997.drop 2501) (ADF1997.drop 2501) 2501 250 XDF1997_9) := by
  unfold XDF1997_10 XDF1997_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_11 : Q.Le XDF1997_11 (LwS gDF1997 (UDF1997.drop 2751) (LDF1997.drop 2751) (ADF1997.drop 2751) 2751 250 XDF1997_10) := by
  unfold XDF1997_11 XDF1997_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_12 : Q.Le XDF1997_12 (LwS gDF1997 (UDF1997.drop 3001) (LDF1997.drop 3001) (ADF1997.drop 3001) 3001 250 XDF1997_11) := by
  unfold XDF1997_12 XDF1997_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_13 : Q.Le XDF1997_13 (LwS gDF1997 (UDF1997.drop 3251) (LDF1997.drop 3251) (ADF1997.drop 3251) 3251 250 XDF1997_12) := by
  unfold XDF1997_13 XDF1997_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_14 : Q.Le XDF1997_14 (LwS gDF1997 (UDF1997.drop 3501) (LDF1997.drop 3501) (ADF1997.drop 3501) 3501 250 XDF1997_13) := by
  unfold XDF1997_14 XDF1997_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_15 : Q.Le XDF1997_15 (LwS gDF1997 (UDF1997.drop 3751) (LDF1997.drop 3751) (ADF1997.drop 3751) 3751 250 XDF1997_14) := by
  unfold XDF1997_15 XDF1997_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_16 : Q.Le XDF1997_16 (LwS gDF1997 (UDF1997.drop 4001) (LDF1997.drop 4001) (ADF1997.drop 4001) 4001 250 XDF1997_15) := by
  unfold XDF1997_16 XDF1997_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_17 : Q.Le XDF1997_17 (LwS gDF1997 (UDF1997.drop 4251) (LDF1997.drop 4251) (ADF1997.drop 4251) 4251 250 XDF1997_16) := by
  unfold XDF1997_17 XDF1997_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_18 : Q.Le XDF1997_18 (LwS gDF1997 (UDF1997.drop 4501) (LDF1997.drop 4501) (ADF1997.drop 4501) 4501 250 XDF1997_17) := by
  unfold XDF1997_18 XDF1997_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_19 : Q.Le XDF1997_19 (LwS gDF1997 (UDF1997.drop 4751) (LDF1997.drop 4751) (ADF1997.drop 4751) 4751 250 XDF1997_18) := by
  unfold XDF1997_19 XDF1997_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_20 : Q.Le XDF1997_20 (LwS gDF1997 (UDF1997.drop 5001) (LDF1997.drop 5001) (ADF1997.drop 5001) 5001 250 XDF1997_19) := by
  unfold XDF1997_20 XDF1997_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_21 : Q.Le XDF1997_21 (LwS gDF1997 (UDF1997.drop 5251) (LDF1997.drop 5251) (ADF1997.drop 5251) 5251 250 XDF1997_20) := by
  unfold XDF1997_21 XDF1997_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_22 : Q.Le XDF1997_22 (LwS gDF1997 (UDF1997.drop 5501) (LDF1997.drop 5501) (ADF1997.drop 5501) 5501 250 XDF1997_21) := by
  unfold XDF1997_22 XDF1997_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_23 : Q.Le XDF1997_23 (LwS gDF1997 (UDF1997.drop 5751) (LDF1997.drop 5751) (ADF1997.drop 5751) 5751 250 XDF1997_22) := by
  unfold XDF1997_23 XDF1997_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_24 : Q.Le XDF1997_24 (LwS gDF1997 (UDF1997.drop 6001) (LDF1997.drop 6001) (ADF1997.drop 6001) 6001 250 XDF1997_23) := by
  unfold XDF1997_24 XDF1997_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_25 : Q.Le XDF1997_25 (LwS gDF1997 (UDF1997.drop 6251) (LDF1997.drop 6251) (ADF1997.drop 6251) 6251 250 XDF1997_24) := by
  unfold XDF1997_25 XDF1997_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_26 : Q.Le XDF1997_26 (LwS gDF1997 (UDF1997.drop 6501) (LDF1997.drop 6501) (ADF1997.drop 6501) 6501 250 XDF1997_25) := by
  unfold XDF1997_26 XDF1997_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_27 : Q.Le XDF1997_27 (LwS gDF1997 (UDF1997.drop 6751) (LDF1997.drop 6751) (ADF1997.drop 6751) 6751 250 XDF1997_26) := by
  unfold XDF1997_27 XDF1997_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_28 : Q.Le XDF1997_28 (LwS gDF1997 (UDF1997.drop 7001) (LDF1997.drop 7001) (ADF1997.drop 7001) 7001 250 XDF1997_27) := by
  unfold XDF1997_28 XDF1997_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_29 : Q.Le XDF1997_29 (LwS gDF1997 (UDF1997.drop 7251) (LDF1997.drop 7251) (ADF1997.drop 7251) 7251 250 XDF1997_28) := by
  unfold XDF1997_29 XDF1997_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_30 : Q.Le XDF1997_30 (LwS gDF1997 (UDF1997.drop 7501) (LDF1997.drop 7501) (ADF1997.drop 7501) 7501 250 XDF1997_29) := by
  unfold XDF1997_30 XDF1997_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_31 : Q.Le XDF1997_31 (LwS gDF1997 (UDF1997.drop 7751) (LDF1997.drop 7751) (ADF1997.drop 7751) 7751 250 XDF1997_30) := by
  unfold XDF1997_31 XDF1997_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_32 : Q.Le XDF1997_32 (LwS gDF1997 (UDF1997.drop 8001) (LDF1997.drop 8001) (ADF1997.drop 8001) 8001 250 XDF1997_31) := by
  unfold XDF1997_32 XDF1997_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_33 : Q.Le XDF1997_33 (LwS gDF1997 (UDF1997.drop 8251) (LDF1997.drop 8251) (ADF1997.drop 8251) 8251 250 XDF1997_32) := by
  unfold XDF1997_33 XDF1997_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_34 : Q.Le XDF1997_34 (LwS gDF1997 (UDF1997.drop 8501) (LDF1997.drop 8501) (ADF1997.drop 8501) 8501 250 XDF1997_33) := by
  unfold XDF1997_34 XDF1997_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_35 : Q.Le XDF1997_35 (LwS gDF1997 (UDF1997.drop 8751) (LDF1997.drop 8751) (ADF1997.drop 8751) 8751 250 XDF1997_34) := by
  unfold XDF1997_35 XDF1997_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_36 : Q.Le XDF1997_36 (LwS gDF1997 (UDF1997.drop 9001) (LDF1997.drop 9001) (ADF1997.drop 9001) 9001 250 XDF1997_35) := by
  unfold XDF1997_36 XDF1997_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_37 : Q.Le XDF1997_37 (LwS gDF1997 (UDF1997.drop 9251) (LDF1997.drop 9251) (ADF1997.drop 9251) 9251 250 XDF1997_36) := by
  unfold XDF1997_37 XDF1997_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_38 : Q.Le XDF1997_38 (LwS gDF1997 (UDF1997.drop 9501) (LDF1997.drop 9501) (ADF1997.drop 9501) 9501 250 XDF1997_37) := by
  unfold XDF1997_38 XDF1997_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_39 : Q.Le XDF1997_39 (LwS gDF1997 (UDF1997.drop 9751) (LDF1997.drop 9751) (ADF1997.drop 9751) 9751 250 XDF1997_38) := by
  unfold XDF1997_39 XDF1997_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_40 : Q.Le XDF1997_40 (LwS gDF1997 (UDF1997.drop 10001) (LDF1997.drop 10001) (ADF1997.drop 10001) 10001 250 XDF1997_39) := by
  unfold XDF1997_40 XDF1997_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_41 : Q.Le XDF1997_41 (LwS gDF1997 (UDF1997.drop 10251) (LDF1997.drop 10251) (ADF1997.drop 10251) 10251 250 XDF1997_40) := by
  unfold XDF1997_41 XDF1997_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_42 : Q.Le XDF1997_42 (LwS gDF1997 (UDF1997.drop 10501) (LDF1997.drop 10501) (ADF1997.drop 10501) 10501 250 XDF1997_41) := by
  unfold XDF1997_42 XDF1997_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_43 : Q.Le XDF1997_43 (LwS gDF1997 (UDF1997.drop 10751) (LDF1997.drop 10751) (ADF1997.drop 10751) 10751 250 XDF1997_42) := by
  unfold XDF1997_43 XDF1997_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_44 : Q.Le XDF1997_44 (LwS gDF1997 (UDF1997.drop 11001) (LDF1997.drop 11001) (ADF1997.drop 11001) 11001 250 XDF1997_43) := by
  unfold XDF1997_44 XDF1997_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1997_45 : Q.Le XDF1997_45 (LwS gDF1997 (UDF1997.drop 11251) (LDF1997.drop 11251) (ADF1997.drop 11251) 11251 164 XDF1997_44) := by
  unfold XDF1997_45 XDF1997_44; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
