/-
  TDLean.Millennium.BSDCubeDerF1889e -- kernel checks `lwDF1889_0` … `lwFDF1889_51` of `BSDCubeDerF1889` (generated; see `BSDCubeDerF1889`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1889a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwDF1889_0 : Q.Le XDF1889_0 (LwE gDF1889 UDF1889 LDF1889 ADF1889 250) := by unfold XDF1889_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_1 : Q.Le XDF1889_1 (LwS gDF1889 (UDF1889.drop 251) (LDF1889.drop 251) (ADF1889.drop 251) 251 250 XDF1889_0) := by
  unfold XDF1889_1 XDF1889_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_2 : Q.Le XDF1889_2 (LwS gDF1889 (UDF1889.drop 501) (LDF1889.drop 501) (ADF1889.drop 501) 501 250 XDF1889_1) := by
  unfold XDF1889_2 XDF1889_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_3 : Q.Le XDF1889_3 (LwS gDF1889 (UDF1889.drop 751) (LDF1889.drop 751) (ADF1889.drop 751) 751 250 XDF1889_2) := by
  unfold XDF1889_3 XDF1889_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_4 : Q.Le XDF1889_4 (LwS gDF1889 (UDF1889.drop 1001) (LDF1889.drop 1001) (ADF1889.drop 1001) 1001 250 XDF1889_3) := by
  unfold XDF1889_4 XDF1889_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_5 : Q.Le XDF1889_5 (LwS gDF1889 (UDF1889.drop 1251) (LDF1889.drop 1251) (ADF1889.drop 1251) 1251 250 XDF1889_4) := by
  unfold XDF1889_5 XDF1889_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_6 : Q.Le XDF1889_6 (LwS gDF1889 (UDF1889.drop 1501) (LDF1889.drop 1501) (ADF1889.drop 1501) 1501 250 XDF1889_5) := by
  unfold XDF1889_6 XDF1889_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_7 : Q.Le XDF1889_7 (LwS gDF1889 (UDF1889.drop 1751) (LDF1889.drop 1751) (ADF1889.drop 1751) 1751 250 XDF1889_6) := by
  unfold XDF1889_7 XDF1889_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_8 : Q.Le XDF1889_8 (LwS gDF1889 (UDF1889.drop 2001) (LDF1889.drop 2001) (ADF1889.drop 2001) 2001 250 XDF1889_7) := by
  unfold XDF1889_8 XDF1889_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_9 : Q.Le XDF1889_9 (LwS gDF1889 (UDF1889.drop 2251) (LDF1889.drop 2251) (ADF1889.drop 2251) 2251 250 XDF1889_8) := by
  unfold XDF1889_9 XDF1889_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_10 : Q.Le XDF1889_10 (LwS gDF1889 (UDF1889.drop 2501) (LDF1889.drop 2501) (ADF1889.drop 2501) 2501 250 XDF1889_9) := by
  unfold XDF1889_10 XDF1889_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_11 : Q.Le XDF1889_11 (LwS gDF1889 (UDF1889.drop 2751) (LDF1889.drop 2751) (ADF1889.drop 2751) 2751 250 XDF1889_10) := by
  unfold XDF1889_11 XDF1889_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_12 : Q.Le XDF1889_12 (LwS gDF1889 (UDF1889.drop 3001) (LDF1889.drop 3001) (ADF1889.drop 3001) 3001 250 XDF1889_11) := by
  unfold XDF1889_12 XDF1889_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_13 : Q.Le XDF1889_13 (LwS gDF1889 (UDF1889.drop 3251) (LDF1889.drop 3251) (ADF1889.drop 3251) 3251 250 XDF1889_12) := by
  unfold XDF1889_13 XDF1889_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_14 : Q.Le XDF1889_14 (LwS gDF1889 (UDF1889.drop 3501) (LDF1889.drop 3501) (ADF1889.drop 3501) 3501 250 XDF1889_13) := by
  unfold XDF1889_14 XDF1889_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_15 : Q.Le XDF1889_15 (LwS gDF1889 (UDF1889.drop 3751) (LDF1889.drop 3751) (ADF1889.drop 3751) 3751 250 XDF1889_14) := by
  unfold XDF1889_15 XDF1889_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_16 : Q.Le XDF1889_16 (LwS gDF1889 (UDF1889.drop 4001) (LDF1889.drop 4001) (ADF1889.drop 4001) 4001 250 XDF1889_15) := by
  unfold XDF1889_16 XDF1889_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_17 : Q.Le XDF1889_17 (LwS gDF1889 (UDF1889.drop 4251) (LDF1889.drop 4251) (ADF1889.drop 4251) 4251 250 XDF1889_16) := by
  unfold XDF1889_17 XDF1889_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_18 : Q.Le XDF1889_18 (LwS gDF1889 (UDF1889.drop 4501) (LDF1889.drop 4501) (ADF1889.drop 4501) 4501 250 XDF1889_17) := by
  unfold XDF1889_18 XDF1889_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_19 : Q.Le XDF1889_19 (LwS gDF1889 (UDF1889.drop 4751) (LDF1889.drop 4751) (ADF1889.drop 4751) 4751 250 XDF1889_18) := by
  unfold XDF1889_19 XDF1889_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_20 : Q.Le XDF1889_20 (LwS gDF1889 (UDF1889.drop 5001) (LDF1889.drop 5001) (ADF1889.drop 5001) 5001 250 XDF1889_19) := by
  unfold XDF1889_20 XDF1889_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_21 : Q.Le XDF1889_21 (LwS gDF1889 (UDF1889.drop 5251) (LDF1889.drop 5251) (ADF1889.drop 5251) 5251 250 XDF1889_20) := by
  unfold XDF1889_21 XDF1889_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_22 : Q.Le XDF1889_22 (LwS gDF1889 (UDF1889.drop 5501) (LDF1889.drop 5501) (ADF1889.drop 5501) 5501 250 XDF1889_21) := by
  unfold XDF1889_22 XDF1889_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_23 : Q.Le XDF1889_23 (LwS gDF1889 (UDF1889.drop 5751) (LDF1889.drop 5751) (ADF1889.drop 5751) 5751 250 XDF1889_22) := by
  unfold XDF1889_23 XDF1889_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_24 : Q.Le XDF1889_24 (LwS gDF1889 (UDF1889.drop 6001) (LDF1889.drop 6001) (ADF1889.drop 6001) 6001 250 XDF1889_23) := by
  unfold XDF1889_24 XDF1889_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_25 : Q.Le XDF1889_25 (LwS gDF1889 (UDF1889.drop 6251) (LDF1889.drop 6251) (ADF1889.drop 6251) 6251 250 XDF1889_24) := by
  unfold XDF1889_25 XDF1889_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_26 : Q.Le XDF1889_26 (LwS gDF1889 (UDF1889.drop 6501) (LDF1889.drop 6501) (ADF1889.drop 6501) 6501 250 XDF1889_25) := by
  unfold XDF1889_26 XDF1889_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_27 : Q.Le XDF1889_27 (LwS gDF1889 (UDF1889.drop 6751) (LDF1889.drop 6751) (ADF1889.drop 6751) 6751 250 XDF1889_26) := by
  unfold XDF1889_27 XDF1889_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_28 : Q.Le XDF1889_28 (LwS gDF1889 (UDF1889.drop 7001) (LDF1889.drop 7001) (ADF1889.drop 7001) 7001 250 XDF1889_27) := by
  unfold XDF1889_28 XDF1889_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_29 : Q.Le XDF1889_29 (LwS gDF1889 (UDF1889.drop 7251) (LDF1889.drop 7251) (ADF1889.drop 7251) 7251 250 XDF1889_28) := by
  unfold XDF1889_29 XDF1889_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_30 : Q.Le XDF1889_30 (LwS gDF1889 (UDF1889.drop 7501) (LDF1889.drop 7501) (ADF1889.drop 7501) 7501 250 XDF1889_29) := by
  unfold XDF1889_30 XDF1889_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_31 : Q.Le XDF1889_31 (LwS gDF1889 (UDF1889.drop 7751) (LDF1889.drop 7751) (ADF1889.drop 7751) 7751 250 XDF1889_30) := by
  unfold XDF1889_31 XDF1889_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_32 : Q.Le XDF1889_32 (LwS gDF1889 (UDF1889.drop 8001) (LDF1889.drop 8001) (ADF1889.drop 8001) 8001 250 XDF1889_31) := by
  unfold XDF1889_32 XDF1889_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_33 : Q.Le XDF1889_33 (LwS gDF1889 (UDF1889.drop 8251) (LDF1889.drop 8251) (ADF1889.drop 8251) 8251 250 XDF1889_32) := by
  unfold XDF1889_33 XDF1889_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_34 : Q.Le XDF1889_34 (LwS gDF1889 (UDF1889.drop 8501) (LDF1889.drop 8501) (ADF1889.drop 8501) 8501 250 XDF1889_33) := by
  unfold XDF1889_34 XDF1889_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_35 : Q.Le XDF1889_35 (LwS gDF1889 (UDF1889.drop 8751) (LDF1889.drop 8751) (ADF1889.drop 8751) 8751 250 XDF1889_34) := by
  unfold XDF1889_35 XDF1889_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_36 : Q.Le XDF1889_36 (LwS gDF1889 (UDF1889.drop 9001) (LDF1889.drop 9001) (ADF1889.drop 9001) 9001 250 XDF1889_35) := by
  unfold XDF1889_36 XDF1889_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_37 : Q.Le XDF1889_37 (LwS gDF1889 (UDF1889.drop 9251) (LDF1889.drop 9251) (ADF1889.drop 9251) 9251 250 XDF1889_36) := by
  unfold XDF1889_37 XDF1889_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_38 : Q.Le XDF1889_38 (LwS gDF1889 (UDF1889.drop 9501) (LDF1889.drop 9501) (ADF1889.drop 9501) 9501 250 XDF1889_37) := by
  unfold XDF1889_38 XDF1889_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_39 : Q.Le XDF1889_39 (LwS gDF1889 (UDF1889.drop 9751) (LDF1889.drop 9751) (ADF1889.drop 9751) 9751 250 XDF1889_38) := by
  unfold XDF1889_39 XDF1889_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_40 : Q.Le XDF1889_40 (LwS gDF1889 (UDF1889.drop 10001) (LDF1889.drop 10001) (ADF1889.drop 10001) 10001 250 XDF1889_39) := by
  unfold XDF1889_40 XDF1889_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_41 : Q.Le XDF1889_41 (LwS gDF1889 (UDF1889.drop 10251) (LDF1889.drop 10251) (ADF1889.drop 10251) 10251 250 XDF1889_40) := by
  unfold XDF1889_41 XDF1889_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_42 : Q.Le XDF1889_42 (LwS gDF1889 (UDF1889.drop 10501) (LDF1889.drop 10501) (ADF1889.drop 10501) 10501 250 XDF1889_41) := by
  unfold XDF1889_42 XDF1889_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_43 : Q.Le XDF1889_43 (LwS gDF1889 (UDF1889.drop 10751) (LDF1889.drop 10751) (ADF1889.drop 10751) 10751 250 XDF1889_42) := by
  unfold XDF1889_43 XDF1889_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_44 : Q.Le XDF1889_44 (LwS gDF1889 (UDF1889.drop 11001) (LDF1889.drop 11001) (ADF1889.drop 11001) 11001 250 XDF1889_43) := by
  unfold XDF1889_44 XDF1889_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_45 : Q.Le XDF1889_45 (LwS gDF1889 (UDF1889.drop 11251) (LDF1889.drop 11251) (ADF1889.drop 11251) 11251 250 XDF1889_44) := by
  unfold XDF1889_45 XDF1889_44; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_46 : Q.Le XDF1889_46 (LwS gDF1889 (UDF1889.drop 11501) (LDF1889.drop 11501) (ADF1889.drop 11501) 11501 250 XDF1889_45) := by
  unfold XDF1889_46 XDF1889_45; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_47 : Q.Le XDF1889_47 (LwS gDF1889 (UDF1889.drop 11751) (LDF1889.drop 11751) (ADF1889.drop 11751) 11751 250 XDF1889_46) := by
  unfold XDF1889_47 XDF1889_46; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_48 : Q.Le XDF1889_48 (LwS gDF1889 (UDF1889.drop 12001) (LDF1889.drop 12001) (ADF1889.drop 12001) 12001 250 XDF1889_47) := by
  unfold XDF1889_48 XDF1889_47; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_49 : Q.Le XDF1889_49 (LwS gDF1889 (UDF1889.drop 12251) (LDF1889.drop 12251) (ADF1889.drop 12251) 12251 250 XDF1889_48) := by
  unfold XDF1889_49 XDF1889_48; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_50 : Q.Le XDF1889_50 (LwS gDF1889 (UDF1889.drop 12501) (LDF1889.drop 12501) (ADF1889.drop 12501) 12501 250 XDF1889_49) := by
  unfold XDF1889_50 XDF1889_49; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1889_51 : Q.Le XDF1889_51 (LwS gDF1889 (UDF1889.drop 12751) (LDF1889.drop 12751) (ADF1889.drop 12751) 12751 10 XDF1889_50) := by
  unfold XDF1889_51 XDF1889_50; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
