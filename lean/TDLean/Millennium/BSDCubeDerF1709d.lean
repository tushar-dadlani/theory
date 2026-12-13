/-
  TDLean.Millennium.BSDCubeDerF1709d -- kernel checks `htbDF1709_2` … `lwFDF1709_42` of `BSDCubeDerF1709` (generated; see `BSDCubeDerF1709`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1709a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1709_2 : ∀ i, i < 2000 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1709_3 : ∀ i, i < 2000 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1709_4 : ∀ i, i < 2000 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1709_5 : ∀ i, i < 657 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1709_0 : Q.Le XDF1709_0 (LwE gDF1709 UDF1709 LDF1709 ADF1709 250) := by unfold XDF1709_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_1 : Q.Le XDF1709_1 (LwS gDF1709 (UDF1709.drop 251) (LDF1709.drop 251) (ADF1709.drop 251) 251 250 XDF1709_0) := by
  unfold XDF1709_1 XDF1709_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_2 : Q.Le XDF1709_2 (LwS gDF1709 (UDF1709.drop 501) (LDF1709.drop 501) (ADF1709.drop 501) 501 250 XDF1709_1) := by
  unfold XDF1709_2 XDF1709_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_3 : Q.Le XDF1709_3 (LwS gDF1709 (UDF1709.drop 751) (LDF1709.drop 751) (ADF1709.drop 751) 751 250 XDF1709_2) := by
  unfold XDF1709_3 XDF1709_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_4 : Q.Le XDF1709_4 (LwS gDF1709 (UDF1709.drop 1001) (LDF1709.drop 1001) (ADF1709.drop 1001) 1001 250 XDF1709_3) := by
  unfold XDF1709_4 XDF1709_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_5 : Q.Le XDF1709_5 (LwS gDF1709 (UDF1709.drop 1251) (LDF1709.drop 1251) (ADF1709.drop 1251) 1251 250 XDF1709_4) := by
  unfold XDF1709_5 XDF1709_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_6 : Q.Le XDF1709_6 (LwS gDF1709 (UDF1709.drop 1501) (LDF1709.drop 1501) (ADF1709.drop 1501) 1501 250 XDF1709_5) := by
  unfold XDF1709_6 XDF1709_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_7 : Q.Le XDF1709_7 (LwS gDF1709 (UDF1709.drop 1751) (LDF1709.drop 1751) (ADF1709.drop 1751) 1751 250 XDF1709_6) := by
  unfold XDF1709_7 XDF1709_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_8 : Q.Le XDF1709_8 (LwS gDF1709 (UDF1709.drop 2001) (LDF1709.drop 2001) (ADF1709.drop 2001) 2001 250 XDF1709_7) := by
  unfold XDF1709_8 XDF1709_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_9 : Q.Le XDF1709_9 (LwS gDF1709 (UDF1709.drop 2251) (LDF1709.drop 2251) (ADF1709.drop 2251) 2251 250 XDF1709_8) := by
  unfold XDF1709_9 XDF1709_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_10 : Q.Le XDF1709_10 (LwS gDF1709 (UDF1709.drop 2501) (LDF1709.drop 2501) (ADF1709.drop 2501) 2501 250 XDF1709_9) := by
  unfold XDF1709_10 XDF1709_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_11 : Q.Le XDF1709_11 (LwS gDF1709 (UDF1709.drop 2751) (LDF1709.drop 2751) (ADF1709.drop 2751) 2751 250 XDF1709_10) := by
  unfold XDF1709_11 XDF1709_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_12 : Q.Le XDF1709_12 (LwS gDF1709 (UDF1709.drop 3001) (LDF1709.drop 3001) (ADF1709.drop 3001) 3001 250 XDF1709_11) := by
  unfold XDF1709_12 XDF1709_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_13 : Q.Le XDF1709_13 (LwS gDF1709 (UDF1709.drop 3251) (LDF1709.drop 3251) (ADF1709.drop 3251) 3251 250 XDF1709_12) := by
  unfold XDF1709_13 XDF1709_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_14 : Q.Le XDF1709_14 (LwS gDF1709 (UDF1709.drop 3501) (LDF1709.drop 3501) (ADF1709.drop 3501) 3501 250 XDF1709_13) := by
  unfold XDF1709_14 XDF1709_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_15 : Q.Le XDF1709_15 (LwS gDF1709 (UDF1709.drop 3751) (LDF1709.drop 3751) (ADF1709.drop 3751) 3751 250 XDF1709_14) := by
  unfold XDF1709_15 XDF1709_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_16 : Q.Le XDF1709_16 (LwS gDF1709 (UDF1709.drop 4001) (LDF1709.drop 4001) (ADF1709.drop 4001) 4001 250 XDF1709_15) := by
  unfold XDF1709_16 XDF1709_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_17 : Q.Le XDF1709_17 (LwS gDF1709 (UDF1709.drop 4251) (LDF1709.drop 4251) (ADF1709.drop 4251) 4251 250 XDF1709_16) := by
  unfold XDF1709_17 XDF1709_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_18 : Q.Le XDF1709_18 (LwS gDF1709 (UDF1709.drop 4501) (LDF1709.drop 4501) (ADF1709.drop 4501) 4501 250 XDF1709_17) := by
  unfold XDF1709_18 XDF1709_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_19 : Q.Le XDF1709_19 (LwS gDF1709 (UDF1709.drop 4751) (LDF1709.drop 4751) (ADF1709.drop 4751) 4751 250 XDF1709_18) := by
  unfold XDF1709_19 XDF1709_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_20 : Q.Le XDF1709_20 (LwS gDF1709 (UDF1709.drop 5001) (LDF1709.drop 5001) (ADF1709.drop 5001) 5001 250 XDF1709_19) := by
  unfold XDF1709_20 XDF1709_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_21 : Q.Le XDF1709_21 (LwS gDF1709 (UDF1709.drop 5251) (LDF1709.drop 5251) (ADF1709.drop 5251) 5251 250 XDF1709_20) := by
  unfold XDF1709_21 XDF1709_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_22 : Q.Le XDF1709_22 (LwS gDF1709 (UDF1709.drop 5501) (LDF1709.drop 5501) (ADF1709.drop 5501) 5501 250 XDF1709_21) := by
  unfold XDF1709_22 XDF1709_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_23 : Q.Le XDF1709_23 (LwS gDF1709 (UDF1709.drop 5751) (LDF1709.drop 5751) (ADF1709.drop 5751) 5751 250 XDF1709_22) := by
  unfold XDF1709_23 XDF1709_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_24 : Q.Le XDF1709_24 (LwS gDF1709 (UDF1709.drop 6001) (LDF1709.drop 6001) (ADF1709.drop 6001) 6001 250 XDF1709_23) := by
  unfold XDF1709_24 XDF1709_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_25 : Q.Le XDF1709_25 (LwS gDF1709 (UDF1709.drop 6251) (LDF1709.drop 6251) (ADF1709.drop 6251) 6251 250 XDF1709_24) := by
  unfold XDF1709_25 XDF1709_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_26 : Q.Le XDF1709_26 (LwS gDF1709 (UDF1709.drop 6501) (LDF1709.drop 6501) (ADF1709.drop 6501) 6501 250 XDF1709_25) := by
  unfold XDF1709_26 XDF1709_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_27 : Q.Le XDF1709_27 (LwS gDF1709 (UDF1709.drop 6751) (LDF1709.drop 6751) (ADF1709.drop 6751) 6751 250 XDF1709_26) := by
  unfold XDF1709_27 XDF1709_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_28 : Q.Le XDF1709_28 (LwS gDF1709 (UDF1709.drop 7001) (LDF1709.drop 7001) (ADF1709.drop 7001) 7001 250 XDF1709_27) := by
  unfold XDF1709_28 XDF1709_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_29 : Q.Le XDF1709_29 (LwS gDF1709 (UDF1709.drop 7251) (LDF1709.drop 7251) (ADF1709.drop 7251) 7251 250 XDF1709_28) := by
  unfold XDF1709_29 XDF1709_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_30 : Q.Le XDF1709_30 (LwS gDF1709 (UDF1709.drop 7501) (LDF1709.drop 7501) (ADF1709.drop 7501) 7501 250 XDF1709_29) := by
  unfold XDF1709_30 XDF1709_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_31 : Q.Le XDF1709_31 (LwS gDF1709 (UDF1709.drop 7751) (LDF1709.drop 7751) (ADF1709.drop 7751) 7751 250 XDF1709_30) := by
  unfold XDF1709_31 XDF1709_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_32 : Q.Le XDF1709_32 (LwS gDF1709 (UDF1709.drop 8001) (LDF1709.drop 8001) (ADF1709.drop 8001) 8001 250 XDF1709_31) := by
  unfold XDF1709_32 XDF1709_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_33 : Q.Le XDF1709_33 (LwS gDF1709 (UDF1709.drop 8251) (LDF1709.drop 8251) (ADF1709.drop 8251) 8251 250 XDF1709_32) := by
  unfold XDF1709_33 XDF1709_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_34 : Q.Le XDF1709_34 (LwS gDF1709 (UDF1709.drop 8501) (LDF1709.drop 8501) (ADF1709.drop 8501) 8501 250 XDF1709_33) := by
  unfold XDF1709_34 XDF1709_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_35 : Q.Le XDF1709_35 (LwS gDF1709 (UDF1709.drop 8751) (LDF1709.drop 8751) (ADF1709.drop 8751) 8751 250 XDF1709_34) := by
  unfold XDF1709_35 XDF1709_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_36 : Q.Le XDF1709_36 (LwS gDF1709 (UDF1709.drop 9001) (LDF1709.drop 9001) (ADF1709.drop 9001) 9001 250 XDF1709_35) := by
  unfold XDF1709_36 XDF1709_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_37 : Q.Le XDF1709_37 (LwS gDF1709 (UDF1709.drop 9251) (LDF1709.drop 9251) (ADF1709.drop 9251) 9251 250 XDF1709_36) := by
  unfold XDF1709_37 XDF1709_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_38 : Q.Le XDF1709_38 (LwS gDF1709 (UDF1709.drop 9501) (LDF1709.drop 9501) (ADF1709.drop 9501) 9501 250 XDF1709_37) := by
  unfold XDF1709_38 XDF1709_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_39 : Q.Le XDF1709_39 (LwS gDF1709 (UDF1709.drop 9751) (LDF1709.drop 9751) (ADF1709.drop 9751) 9751 250 XDF1709_38) := by
  unfold XDF1709_39 XDF1709_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_40 : Q.Le XDF1709_40 (LwS gDF1709 (UDF1709.drop 10001) (LDF1709.drop 10001) (ADF1709.drop 10001) 10001 250 XDF1709_39) := by
  unfold XDF1709_40 XDF1709_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_41 : Q.Le XDF1709_41 (LwS gDF1709 (UDF1709.drop 10251) (LDF1709.drop 10251) (ADF1709.drop 10251) 10251 250 XDF1709_40) := by
  unfold XDF1709_41 XDF1709_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1709_42 : Q.Le XDF1709_42 (LwS gDF1709 (UDF1709.drop 10501) (LDF1709.drop 10501) (ADF1709.drop 10501) 10501 156 XDF1709_41) := by
  unfold XDF1709_42 XDF1709_41; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
