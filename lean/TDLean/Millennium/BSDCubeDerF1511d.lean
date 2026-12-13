/-
  TDLean.Millennium.BSDCubeDerF1511d -- kernel checks `htbDF1511_2` … `lwFDF1511_37` of `BSDCubeDerF1511` (generated; see `BSDCubeDerF1511`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1511a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1511_2 : ∀ i, i < 2000 → TbOKF (4 * (-15411067 : ℤ) + 1) trDF1511 stDF1511 pdDF1511 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1511_3 : ∀ i, i < 2000 → TbOKF (4 * (-15411067 : ℤ) + 1) trDF1511 stDF1511 pdDF1511 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1511_4 : ∀ i, i < 1422 → TbOKF (4 * (-15411067 : ℤ) + 1) trDF1511 stDF1511 pdDF1511 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1511_0 : Q.Le XDF1511_0 (LwE gDF1511 UDF1511 LDF1511 ADF1511 250) := by unfold XDF1511_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_1 : Q.Le XDF1511_1 (LwS gDF1511 (UDF1511.drop 251) (LDF1511.drop 251) (ADF1511.drop 251) 251 250 XDF1511_0) := by
  unfold XDF1511_1 XDF1511_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_2 : Q.Le XDF1511_2 (LwS gDF1511 (UDF1511.drop 501) (LDF1511.drop 501) (ADF1511.drop 501) 501 250 XDF1511_1) := by
  unfold XDF1511_2 XDF1511_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_3 : Q.Le XDF1511_3 (LwS gDF1511 (UDF1511.drop 751) (LDF1511.drop 751) (ADF1511.drop 751) 751 250 XDF1511_2) := by
  unfold XDF1511_3 XDF1511_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_4 : Q.Le XDF1511_4 (LwS gDF1511 (UDF1511.drop 1001) (LDF1511.drop 1001) (ADF1511.drop 1001) 1001 250 XDF1511_3) := by
  unfold XDF1511_4 XDF1511_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_5 : Q.Le XDF1511_5 (LwS gDF1511 (UDF1511.drop 1251) (LDF1511.drop 1251) (ADF1511.drop 1251) 1251 250 XDF1511_4) := by
  unfold XDF1511_5 XDF1511_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_6 : Q.Le XDF1511_6 (LwS gDF1511 (UDF1511.drop 1501) (LDF1511.drop 1501) (ADF1511.drop 1501) 1501 250 XDF1511_5) := by
  unfold XDF1511_6 XDF1511_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_7 : Q.Le XDF1511_7 (LwS gDF1511 (UDF1511.drop 1751) (LDF1511.drop 1751) (ADF1511.drop 1751) 1751 250 XDF1511_6) := by
  unfold XDF1511_7 XDF1511_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_8 : Q.Le XDF1511_8 (LwS gDF1511 (UDF1511.drop 2001) (LDF1511.drop 2001) (ADF1511.drop 2001) 2001 250 XDF1511_7) := by
  unfold XDF1511_8 XDF1511_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_9 : Q.Le XDF1511_9 (LwS gDF1511 (UDF1511.drop 2251) (LDF1511.drop 2251) (ADF1511.drop 2251) 2251 250 XDF1511_8) := by
  unfold XDF1511_9 XDF1511_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_10 : Q.Le XDF1511_10 (LwS gDF1511 (UDF1511.drop 2501) (LDF1511.drop 2501) (ADF1511.drop 2501) 2501 250 XDF1511_9) := by
  unfold XDF1511_10 XDF1511_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_11 : Q.Le XDF1511_11 (LwS gDF1511 (UDF1511.drop 2751) (LDF1511.drop 2751) (ADF1511.drop 2751) 2751 250 XDF1511_10) := by
  unfold XDF1511_11 XDF1511_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_12 : Q.Le XDF1511_12 (LwS gDF1511 (UDF1511.drop 3001) (LDF1511.drop 3001) (ADF1511.drop 3001) 3001 250 XDF1511_11) := by
  unfold XDF1511_12 XDF1511_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_13 : Q.Le XDF1511_13 (LwS gDF1511 (UDF1511.drop 3251) (LDF1511.drop 3251) (ADF1511.drop 3251) 3251 250 XDF1511_12) := by
  unfold XDF1511_13 XDF1511_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_14 : Q.Le XDF1511_14 (LwS gDF1511 (UDF1511.drop 3501) (LDF1511.drop 3501) (ADF1511.drop 3501) 3501 250 XDF1511_13) := by
  unfold XDF1511_14 XDF1511_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_15 : Q.Le XDF1511_15 (LwS gDF1511 (UDF1511.drop 3751) (LDF1511.drop 3751) (ADF1511.drop 3751) 3751 250 XDF1511_14) := by
  unfold XDF1511_15 XDF1511_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_16 : Q.Le XDF1511_16 (LwS gDF1511 (UDF1511.drop 4001) (LDF1511.drop 4001) (ADF1511.drop 4001) 4001 250 XDF1511_15) := by
  unfold XDF1511_16 XDF1511_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_17 : Q.Le XDF1511_17 (LwS gDF1511 (UDF1511.drop 4251) (LDF1511.drop 4251) (ADF1511.drop 4251) 4251 250 XDF1511_16) := by
  unfold XDF1511_17 XDF1511_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_18 : Q.Le XDF1511_18 (LwS gDF1511 (UDF1511.drop 4501) (LDF1511.drop 4501) (ADF1511.drop 4501) 4501 250 XDF1511_17) := by
  unfold XDF1511_18 XDF1511_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_19 : Q.Le XDF1511_19 (LwS gDF1511 (UDF1511.drop 4751) (LDF1511.drop 4751) (ADF1511.drop 4751) 4751 250 XDF1511_18) := by
  unfold XDF1511_19 XDF1511_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_20 : Q.Le XDF1511_20 (LwS gDF1511 (UDF1511.drop 5001) (LDF1511.drop 5001) (ADF1511.drop 5001) 5001 250 XDF1511_19) := by
  unfold XDF1511_20 XDF1511_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_21 : Q.Le XDF1511_21 (LwS gDF1511 (UDF1511.drop 5251) (LDF1511.drop 5251) (ADF1511.drop 5251) 5251 250 XDF1511_20) := by
  unfold XDF1511_21 XDF1511_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_22 : Q.Le XDF1511_22 (LwS gDF1511 (UDF1511.drop 5501) (LDF1511.drop 5501) (ADF1511.drop 5501) 5501 250 XDF1511_21) := by
  unfold XDF1511_22 XDF1511_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_23 : Q.Le XDF1511_23 (LwS gDF1511 (UDF1511.drop 5751) (LDF1511.drop 5751) (ADF1511.drop 5751) 5751 250 XDF1511_22) := by
  unfold XDF1511_23 XDF1511_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_24 : Q.Le XDF1511_24 (LwS gDF1511 (UDF1511.drop 6001) (LDF1511.drop 6001) (ADF1511.drop 6001) 6001 250 XDF1511_23) := by
  unfold XDF1511_24 XDF1511_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_25 : Q.Le XDF1511_25 (LwS gDF1511 (UDF1511.drop 6251) (LDF1511.drop 6251) (ADF1511.drop 6251) 6251 250 XDF1511_24) := by
  unfold XDF1511_25 XDF1511_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_26 : Q.Le XDF1511_26 (LwS gDF1511 (UDF1511.drop 6501) (LDF1511.drop 6501) (ADF1511.drop 6501) 6501 250 XDF1511_25) := by
  unfold XDF1511_26 XDF1511_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_27 : Q.Le XDF1511_27 (LwS gDF1511 (UDF1511.drop 6751) (LDF1511.drop 6751) (ADF1511.drop 6751) 6751 250 XDF1511_26) := by
  unfold XDF1511_27 XDF1511_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_28 : Q.Le XDF1511_28 (LwS gDF1511 (UDF1511.drop 7001) (LDF1511.drop 7001) (ADF1511.drop 7001) 7001 250 XDF1511_27) := by
  unfold XDF1511_28 XDF1511_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_29 : Q.Le XDF1511_29 (LwS gDF1511 (UDF1511.drop 7251) (LDF1511.drop 7251) (ADF1511.drop 7251) 7251 250 XDF1511_28) := by
  unfold XDF1511_29 XDF1511_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_30 : Q.Le XDF1511_30 (LwS gDF1511 (UDF1511.drop 7501) (LDF1511.drop 7501) (ADF1511.drop 7501) 7501 250 XDF1511_29) := by
  unfold XDF1511_30 XDF1511_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_31 : Q.Le XDF1511_31 (LwS gDF1511 (UDF1511.drop 7751) (LDF1511.drop 7751) (ADF1511.drop 7751) 7751 250 XDF1511_30) := by
  unfold XDF1511_31 XDF1511_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_32 : Q.Le XDF1511_32 (LwS gDF1511 (UDF1511.drop 8001) (LDF1511.drop 8001) (ADF1511.drop 8001) 8001 250 XDF1511_31) := by
  unfold XDF1511_32 XDF1511_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_33 : Q.Le XDF1511_33 (LwS gDF1511 (UDF1511.drop 8251) (LDF1511.drop 8251) (ADF1511.drop 8251) 8251 250 XDF1511_32) := by
  unfold XDF1511_33 XDF1511_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_34 : Q.Le XDF1511_34 (LwS gDF1511 (UDF1511.drop 8501) (LDF1511.drop 8501) (ADF1511.drop 8501) 8501 250 XDF1511_33) := by
  unfold XDF1511_34 XDF1511_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_35 : Q.Le XDF1511_35 (LwS gDF1511 (UDF1511.drop 8751) (LDF1511.drop 8751) (ADF1511.drop 8751) 8751 250 XDF1511_34) := by
  unfold XDF1511_35 XDF1511_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_36 : Q.Le XDF1511_36 (LwS gDF1511 (UDF1511.drop 9001) (LDF1511.drop 9001) (ADF1511.drop 9001) 9001 250 XDF1511_35) := by
  unfold XDF1511_36 XDF1511_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1511_37 : Q.Le XDF1511_37 (LwS gDF1511 (UDF1511.drop 9251) (LDF1511.drop 9251) (ADF1511.drop 9251) 9251 171 XDF1511_36) := by
  unfold XDF1511_37 XDF1511_36; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
