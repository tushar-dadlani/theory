/-
  TDLean.Millennium.BSDCubeDerF1907d -- kernel checks `htbDF1907_2` … `lwFDF1907_43` of `BSDCubeDerF1907` (generated; see `BSDCubeDerF1907`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1907a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1907_2 : ∀ i, i < 2000 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1907_3 : ∀ i, i < 2000 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1907_4 : ∀ i, i < 2000 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1907_5 : ∀ i, i < 900 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1907_0 : Q.Le XDF1907_0 (LwE gDF1907 UDF1907 LDF1907 ADF1907 250) := by unfold XDF1907_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_1 : Q.Le XDF1907_1 (LwS gDF1907 (UDF1907.drop 251) (LDF1907.drop 251) (ADF1907.drop 251) 251 250 XDF1907_0) := by
  unfold XDF1907_1 XDF1907_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_2 : Q.Le XDF1907_2 (LwS gDF1907 (UDF1907.drop 501) (LDF1907.drop 501) (ADF1907.drop 501) 501 250 XDF1907_1) := by
  unfold XDF1907_2 XDF1907_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_3 : Q.Le XDF1907_3 (LwS gDF1907 (UDF1907.drop 751) (LDF1907.drop 751) (ADF1907.drop 751) 751 250 XDF1907_2) := by
  unfold XDF1907_3 XDF1907_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_4 : Q.Le XDF1907_4 (LwS gDF1907 (UDF1907.drop 1001) (LDF1907.drop 1001) (ADF1907.drop 1001) 1001 250 XDF1907_3) := by
  unfold XDF1907_4 XDF1907_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_5 : Q.Le XDF1907_5 (LwS gDF1907 (UDF1907.drop 1251) (LDF1907.drop 1251) (ADF1907.drop 1251) 1251 250 XDF1907_4) := by
  unfold XDF1907_5 XDF1907_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_6 : Q.Le XDF1907_6 (LwS gDF1907 (UDF1907.drop 1501) (LDF1907.drop 1501) (ADF1907.drop 1501) 1501 250 XDF1907_5) := by
  unfold XDF1907_6 XDF1907_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_7 : Q.Le XDF1907_7 (LwS gDF1907 (UDF1907.drop 1751) (LDF1907.drop 1751) (ADF1907.drop 1751) 1751 250 XDF1907_6) := by
  unfold XDF1907_7 XDF1907_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_8 : Q.Le XDF1907_8 (LwS gDF1907 (UDF1907.drop 2001) (LDF1907.drop 2001) (ADF1907.drop 2001) 2001 250 XDF1907_7) := by
  unfold XDF1907_8 XDF1907_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_9 : Q.Le XDF1907_9 (LwS gDF1907 (UDF1907.drop 2251) (LDF1907.drop 2251) (ADF1907.drop 2251) 2251 250 XDF1907_8) := by
  unfold XDF1907_9 XDF1907_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_10 : Q.Le XDF1907_10 (LwS gDF1907 (UDF1907.drop 2501) (LDF1907.drop 2501) (ADF1907.drop 2501) 2501 250 XDF1907_9) := by
  unfold XDF1907_10 XDF1907_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_11 : Q.Le XDF1907_11 (LwS gDF1907 (UDF1907.drop 2751) (LDF1907.drop 2751) (ADF1907.drop 2751) 2751 250 XDF1907_10) := by
  unfold XDF1907_11 XDF1907_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_12 : Q.Le XDF1907_12 (LwS gDF1907 (UDF1907.drop 3001) (LDF1907.drop 3001) (ADF1907.drop 3001) 3001 250 XDF1907_11) := by
  unfold XDF1907_12 XDF1907_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_13 : Q.Le XDF1907_13 (LwS gDF1907 (UDF1907.drop 3251) (LDF1907.drop 3251) (ADF1907.drop 3251) 3251 250 XDF1907_12) := by
  unfold XDF1907_13 XDF1907_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_14 : Q.Le XDF1907_14 (LwS gDF1907 (UDF1907.drop 3501) (LDF1907.drop 3501) (ADF1907.drop 3501) 3501 250 XDF1907_13) := by
  unfold XDF1907_14 XDF1907_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_15 : Q.Le XDF1907_15 (LwS gDF1907 (UDF1907.drop 3751) (LDF1907.drop 3751) (ADF1907.drop 3751) 3751 250 XDF1907_14) := by
  unfold XDF1907_15 XDF1907_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_16 : Q.Le XDF1907_16 (LwS gDF1907 (UDF1907.drop 4001) (LDF1907.drop 4001) (ADF1907.drop 4001) 4001 250 XDF1907_15) := by
  unfold XDF1907_16 XDF1907_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_17 : Q.Le XDF1907_17 (LwS gDF1907 (UDF1907.drop 4251) (LDF1907.drop 4251) (ADF1907.drop 4251) 4251 250 XDF1907_16) := by
  unfold XDF1907_17 XDF1907_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_18 : Q.Le XDF1907_18 (LwS gDF1907 (UDF1907.drop 4501) (LDF1907.drop 4501) (ADF1907.drop 4501) 4501 250 XDF1907_17) := by
  unfold XDF1907_18 XDF1907_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_19 : Q.Le XDF1907_19 (LwS gDF1907 (UDF1907.drop 4751) (LDF1907.drop 4751) (ADF1907.drop 4751) 4751 250 XDF1907_18) := by
  unfold XDF1907_19 XDF1907_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_20 : Q.Le XDF1907_20 (LwS gDF1907 (UDF1907.drop 5001) (LDF1907.drop 5001) (ADF1907.drop 5001) 5001 250 XDF1907_19) := by
  unfold XDF1907_20 XDF1907_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_21 : Q.Le XDF1907_21 (LwS gDF1907 (UDF1907.drop 5251) (LDF1907.drop 5251) (ADF1907.drop 5251) 5251 250 XDF1907_20) := by
  unfold XDF1907_21 XDF1907_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_22 : Q.Le XDF1907_22 (LwS gDF1907 (UDF1907.drop 5501) (LDF1907.drop 5501) (ADF1907.drop 5501) 5501 250 XDF1907_21) := by
  unfold XDF1907_22 XDF1907_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_23 : Q.Le XDF1907_23 (LwS gDF1907 (UDF1907.drop 5751) (LDF1907.drop 5751) (ADF1907.drop 5751) 5751 250 XDF1907_22) := by
  unfold XDF1907_23 XDF1907_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_24 : Q.Le XDF1907_24 (LwS gDF1907 (UDF1907.drop 6001) (LDF1907.drop 6001) (ADF1907.drop 6001) 6001 250 XDF1907_23) := by
  unfold XDF1907_24 XDF1907_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_25 : Q.Le XDF1907_25 (LwS gDF1907 (UDF1907.drop 6251) (LDF1907.drop 6251) (ADF1907.drop 6251) 6251 250 XDF1907_24) := by
  unfold XDF1907_25 XDF1907_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_26 : Q.Le XDF1907_26 (LwS gDF1907 (UDF1907.drop 6501) (LDF1907.drop 6501) (ADF1907.drop 6501) 6501 250 XDF1907_25) := by
  unfold XDF1907_26 XDF1907_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_27 : Q.Le XDF1907_27 (LwS gDF1907 (UDF1907.drop 6751) (LDF1907.drop 6751) (ADF1907.drop 6751) 6751 250 XDF1907_26) := by
  unfold XDF1907_27 XDF1907_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_28 : Q.Le XDF1907_28 (LwS gDF1907 (UDF1907.drop 7001) (LDF1907.drop 7001) (ADF1907.drop 7001) 7001 250 XDF1907_27) := by
  unfold XDF1907_28 XDF1907_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_29 : Q.Le XDF1907_29 (LwS gDF1907 (UDF1907.drop 7251) (LDF1907.drop 7251) (ADF1907.drop 7251) 7251 250 XDF1907_28) := by
  unfold XDF1907_29 XDF1907_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_30 : Q.Le XDF1907_30 (LwS gDF1907 (UDF1907.drop 7501) (LDF1907.drop 7501) (ADF1907.drop 7501) 7501 250 XDF1907_29) := by
  unfold XDF1907_30 XDF1907_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_31 : Q.Le XDF1907_31 (LwS gDF1907 (UDF1907.drop 7751) (LDF1907.drop 7751) (ADF1907.drop 7751) 7751 250 XDF1907_30) := by
  unfold XDF1907_31 XDF1907_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_32 : Q.Le XDF1907_32 (LwS gDF1907 (UDF1907.drop 8001) (LDF1907.drop 8001) (ADF1907.drop 8001) 8001 250 XDF1907_31) := by
  unfold XDF1907_32 XDF1907_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_33 : Q.Le XDF1907_33 (LwS gDF1907 (UDF1907.drop 8251) (LDF1907.drop 8251) (ADF1907.drop 8251) 8251 250 XDF1907_32) := by
  unfold XDF1907_33 XDF1907_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_34 : Q.Le XDF1907_34 (LwS gDF1907 (UDF1907.drop 8501) (LDF1907.drop 8501) (ADF1907.drop 8501) 8501 250 XDF1907_33) := by
  unfold XDF1907_34 XDF1907_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_35 : Q.Le XDF1907_35 (LwS gDF1907 (UDF1907.drop 8751) (LDF1907.drop 8751) (ADF1907.drop 8751) 8751 250 XDF1907_34) := by
  unfold XDF1907_35 XDF1907_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_36 : Q.Le XDF1907_36 (LwS gDF1907 (UDF1907.drop 9001) (LDF1907.drop 9001) (ADF1907.drop 9001) 9001 250 XDF1907_35) := by
  unfold XDF1907_36 XDF1907_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_37 : Q.Le XDF1907_37 (LwS gDF1907 (UDF1907.drop 9251) (LDF1907.drop 9251) (ADF1907.drop 9251) 9251 250 XDF1907_36) := by
  unfold XDF1907_37 XDF1907_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_38 : Q.Le XDF1907_38 (LwS gDF1907 (UDF1907.drop 9501) (LDF1907.drop 9501) (ADF1907.drop 9501) 9501 250 XDF1907_37) := by
  unfold XDF1907_38 XDF1907_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_39 : Q.Le XDF1907_39 (LwS gDF1907 (UDF1907.drop 9751) (LDF1907.drop 9751) (ADF1907.drop 9751) 9751 250 XDF1907_38) := by
  unfold XDF1907_39 XDF1907_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_40 : Q.Le XDF1907_40 (LwS gDF1907 (UDF1907.drop 10001) (LDF1907.drop 10001) (ADF1907.drop 10001) 10001 250 XDF1907_39) := by
  unfold XDF1907_40 XDF1907_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_41 : Q.Le XDF1907_41 (LwS gDF1907 (UDF1907.drop 10251) (LDF1907.drop 10251) (ADF1907.drop 10251) 10251 250 XDF1907_40) := by
  unfold XDF1907_41 XDF1907_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_42 : Q.Le XDF1907_42 (LwS gDF1907 (UDF1907.drop 10501) (LDF1907.drop 10501) (ADF1907.drop 10501) 10501 250 XDF1907_41) := by
  unfold XDF1907_42 XDF1907_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1907_43 : Q.Le XDF1907_43 (LwS gDF1907 (UDF1907.drop 10751) (LDF1907.drop 10751) (ADF1907.drop 10751) 10751 149 XDF1907_42) := by
  unfold XDF1907_43 XDF1907_42; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
