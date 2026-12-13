/-
  TDLean.Millennium.BSDCubeDerF1979e -- kernel checks `lwDF1979_0` … `lwFDF1979_45` of `BSDCubeDerF1979` (generated; see `BSDCubeDerF1979`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1979a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwDF1979_0 : Q.Le XDF1979_0 (LwE gDF1979 UDF1979 LDF1979 ADF1979 250) := by unfold XDF1979_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_1 : Q.Le XDF1979_1 (LwS gDF1979 (UDF1979.drop 251) (LDF1979.drop 251) (ADF1979.drop 251) 251 250 XDF1979_0) := by
  unfold XDF1979_1 XDF1979_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_2 : Q.Le XDF1979_2 (LwS gDF1979 (UDF1979.drop 501) (LDF1979.drop 501) (ADF1979.drop 501) 501 250 XDF1979_1) := by
  unfold XDF1979_2 XDF1979_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_3 : Q.Le XDF1979_3 (LwS gDF1979 (UDF1979.drop 751) (LDF1979.drop 751) (ADF1979.drop 751) 751 250 XDF1979_2) := by
  unfold XDF1979_3 XDF1979_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_4 : Q.Le XDF1979_4 (LwS gDF1979 (UDF1979.drop 1001) (LDF1979.drop 1001) (ADF1979.drop 1001) 1001 250 XDF1979_3) := by
  unfold XDF1979_4 XDF1979_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_5 : Q.Le XDF1979_5 (LwS gDF1979 (UDF1979.drop 1251) (LDF1979.drop 1251) (ADF1979.drop 1251) 1251 250 XDF1979_4) := by
  unfold XDF1979_5 XDF1979_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_6 : Q.Le XDF1979_6 (LwS gDF1979 (UDF1979.drop 1501) (LDF1979.drop 1501) (ADF1979.drop 1501) 1501 250 XDF1979_5) := by
  unfold XDF1979_6 XDF1979_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_7 : Q.Le XDF1979_7 (LwS gDF1979 (UDF1979.drop 1751) (LDF1979.drop 1751) (ADF1979.drop 1751) 1751 250 XDF1979_6) := by
  unfold XDF1979_7 XDF1979_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_8 : Q.Le XDF1979_8 (LwS gDF1979 (UDF1979.drop 2001) (LDF1979.drop 2001) (ADF1979.drop 2001) 2001 250 XDF1979_7) := by
  unfold XDF1979_8 XDF1979_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_9 : Q.Le XDF1979_9 (LwS gDF1979 (UDF1979.drop 2251) (LDF1979.drop 2251) (ADF1979.drop 2251) 2251 250 XDF1979_8) := by
  unfold XDF1979_9 XDF1979_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_10 : Q.Le XDF1979_10 (LwS gDF1979 (UDF1979.drop 2501) (LDF1979.drop 2501) (ADF1979.drop 2501) 2501 250 XDF1979_9) := by
  unfold XDF1979_10 XDF1979_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_11 : Q.Le XDF1979_11 (LwS gDF1979 (UDF1979.drop 2751) (LDF1979.drop 2751) (ADF1979.drop 2751) 2751 250 XDF1979_10) := by
  unfold XDF1979_11 XDF1979_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_12 : Q.Le XDF1979_12 (LwS gDF1979 (UDF1979.drop 3001) (LDF1979.drop 3001) (ADF1979.drop 3001) 3001 250 XDF1979_11) := by
  unfold XDF1979_12 XDF1979_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_13 : Q.Le XDF1979_13 (LwS gDF1979 (UDF1979.drop 3251) (LDF1979.drop 3251) (ADF1979.drop 3251) 3251 250 XDF1979_12) := by
  unfold XDF1979_13 XDF1979_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_14 : Q.Le XDF1979_14 (LwS gDF1979 (UDF1979.drop 3501) (LDF1979.drop 3501) (ADF1979.drop 3501) 3501 250 XDF1979_13) := by
  unfold XDF1979_14 XDF1979_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_15 : Q.Le XDF1979_15 (LwS gDF1979 (UDF1979.drop 3751) (LDF1979.drop 3751) (ADF1979.drop 3751) 3751 250 XDF1979_14) := by
  unfold XDF1979_15 XDF1979_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_16 : Q.Le XDF1979_16 (LwS gDF1979 (UDF1979.drop 4001) (LDF1979.drop 4001) (ADF1979.drop 4001) 4001 250 XDF1979_15) := by
  unfold XDF1979_16 XDF1979_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_17 : Q.Le XDF1979_17 (LwS gDF1979 (UDF1979.drop 4251) (LDF1979.drop 4251) (ADF1979.drop 4251) 4251 250 XDF1979_16) := by
  unfold XDF1979_17 XDF1979_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_18 : Q.Le XDF1979_18 (LwS gDF1979 (UDF1979.drop 4501) (LDF1979.drop 4501) (ADF1979.drop 4501) 4501 250 XDF1979_17) := by
  unfold XDF1979_18 XDF1979_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_19 : Q.Le XDF1979_19 (LwS gDF1979 (UDF1979.drop 4751) (LDF1979.drop 4751) (ADF1979.drop 4751) 4751 250 XDF1979_18) := by
  unfold XDF1979_19 XDF1979_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_20 : Q.Le XDF1979_20 (LwS gDF1979 (UDF1979.drop 5001) (LDF1979.drop 5001) (ADF1979.drop 5001) 5001 250 XDF1979_19) := by
  unfold XDF1979_20 XDF1979_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_21 : Q.Le XDF1979_21 (LwS gDF1979 (UDF1979.drop 5251) (LDF1979.drop 5251) (ADF1979.drop 5251) 5251 250 XDF1979_20) := by
  unfold XDF1979_21 XDF1979_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_22 : Q.Le XDF1979_22 (LwS gDF1979 (UDF1979.drop 5501) (LDF1979.drop 5501) (ADF1979.drop 5501) 5501 250 XDF1979_21) := by
  unfold XDF1979_22 XDF1979_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_23 : Q.Le XDF1979_23 (LwS gDF1979 (UDF1979.drop 5751) (LDF1979.drop 5751) (ADF1979.drop 5751) 5751 250 XDF1979_22) := by
  unfold XDF1979_23 XDF1979_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_24 : Q.Le XDF1979_24 (LwS gDF1979 (UDF1979.drop 6001) (LDF1979.drop 6001) (ADF1979.drop 6001) 6001 250 XDF1979_23) := by
  unfold XDF1979_24 XDF1979_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_25 : Q.Le XDF1979_25 (LwS gDF1979 (UDF1979.drop 6251) (LDF1979.drop 6251) (ADF1979.drop 6251) 6251 250 XDF1979_24) := by
  unfold XDF1979_25 XDF1979_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_26 : Q.Le XDF1979_26 (LwS gDF1979 (UDF1979.drop 6501) (LDF1979.drop 6501) (ADF1979.drop 6501) 6501 250 XDF1979_25) := by
  unfold XDF1979_26 XDF1979_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_27 : Q.Le XDF1979_27 (LwS gDF1979 (UDF1979.drop 6751) (LDF1979.drop 6751) (ADF1979.drop 6751) 6751 250 XDF1979_26) := by
  unfold XDF1979_27 XDF1979_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_28 : Q.Le XDF1979_28 (LwS gDF1979 (UDF1979.drop 7001) (LDF1979.drop 7001) (ADF1979.drop 7001) 7001 250 XDF1979_27) := by
  unfold XDF1979_28 XDF1979_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_29 : Q.Le XDF1979_29 (LwS gDF1979 (UDF1979.drop 7251) (LDF1979.drop 7251) (ADF1979.drop 7251) 7251 250 XDF1979_28) := by
  unfold XDF1979_29 XDF1979_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_30 : Q.Le XDF1979_30 (LwS gDF1979 (UDF1979.drop 7501) (LDF1979.drop 7501) (ADF1979.drop 7501) 7501 250 XDF1979_29) := by
  unfold XDF1979_30 XDF1979_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_31 : Q.Le XDF1979_31 (LwS gDF1979 (UDF1979.drop 7751) (LDF1979.drop 7751) (ADF1979.drop 7751) 7751 250 XDF1979_30) := by
  unfold XDF1979_31 XDF1979_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_32 : Q.Le XDF1979_32 (LwS gDF1979 (UDF1979.drop 8001) (LDF1979.drop 8001) (ADF1979.drop 8001) 8001 250 XDF1979_31) := by
  unfold XDF1979_32 XDF1979_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_33 : Q.Le XDF1979_33 (LwS gDF1979 (UDF1979.drop 8251) (LDF1979.drop 8251) (ADF1979.drop 8251) 8251 250 XDF1979_32) := by
  unfold XDF1979_33 XDF1979_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_34 : Q.Le XDF1979_34 (LwS gDF1979 (UDF1979.drop 8501) (LDF1979.drop 8501) (ADF1979.drop 8501) 8501 250 XDF1979_33) := by
  unfold XDF1979_34 XDF1979_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_35 : Q.Le XDF1979_35 (LwS gDF1979 (UDF1979.drop 8751) (LDF1979.drop 8751) (ADF1979.drop 8751) 8751 250 XDF1979_34) := by
  unfold XDF1979_35 XDF1979_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_36 : Q.Le XDF1979_36 (LwS gDF1979 (UDF1979.drop 9001) (LDF1979.drop 9001) (ADF1979.drop 9001) 9001 250 XDF1979_35) := by
  unfold XDF1979_36 XDF1979_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_37 : Q.Le XDF1979_37 (LwS gDF1979 (UDF1979.drop 9251) (LDF1979.drop 9251) (ADF1979.drop 9251) 9251 250 XDF1979_36) := by
  unfold XDF1979_37 XDF1979_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_38 : Q.Le XDF1979_38 (LwS gDF1979 (UDF1979.drop 9501) (LDF1979.drop 9501) (ADF1979.drop 9501) 9501 250 XDF1979_37) := by
  unfold XDF1979_38 XDF1979_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_39 : Q.Le XDF1979_39 (LwS gDF1979 (UDF1979.drop 9751) (LDF1979.drop 9751) (ADF1979.drop 9751) 9751 250 XDF1979_38) := by
  unfold XDF1979_39 XDF1979_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_40 : Q.Le XDF1979_40 (LwS gDF1979 (UDF1979.drop 10001) (LDF1979.drop 10001) (ADF1979.drop 10001) 10001 250 XDF1979_39) := by
  unfold XDF1979_40 XDF1979_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_41 : Q.Le XDF1979_41 (LwS gDF1979 (UDF1979.drop 10251) (LDF1979.drop 10251) (ADF1979.drop 10251) 10251 250 XDF1979_40) := by
  unfold XDF1979_41 XDF1979_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_42 : Q.Le XDF1979_42 (LwS gDF1979 (UDF1979.drop 10501) (LDF1979.drop 10501) (ADF1979.drop 10501) 10501 250 XDF1979_41) := by
  unfold XDF1979_42 XDF1979_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_43 : Q.Le XDF1979_43 (LwS gDF1979 (UDF1979.drop 10751) (LDF1979.drop 10751) (ADF1979.drop 10751) 10751 250 XDF1979_42) := by
  unfold XDF1979_43 XDF1979_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_44 : Q.Le XDF1979_44 (LwS gDF1979 (UDF1979.drop 11001) (LDF1979.drop 11001) (ADF1979.drop 11001) 11001 250 XDF1979_43) := by
  unfold XDF1979_44 XDF1979_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1979_45 : Q.Le XDF1979_45 (LwS gDF1979 (UDF1979.drop 11251) (LDF1979.drop 11251) (ADF1979.drop 11251) 11251 61 XDF1979_44) := by
  unfold XDF1979_45 XDF1979_44; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
