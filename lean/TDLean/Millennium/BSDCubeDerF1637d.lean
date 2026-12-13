/-
  TDLean.Millennium.BSDCubeDerF1637d -- kernel checks `htbDF1637_2` … `lwFDF1637_40` of `BSDCubeDerF1637` (generated; see `BSDCubeDerF1637`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1637a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1637_2 : ∀ i, i < 2000 → TbOKF (4 * (-18088441 : ℤ) + 1) trDF1637 stDF1637 pdDF1637 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1637_3 : ∀ i, i < 2000 → TbOKF (4 * (-18088441 : ℤ) + 1) trDF1637 stDF1637 pdDF1637 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1637_4 : ∀ i, i < 2000 → TbOKF (4 * (-18088441 : ℤ) + 1) trDF1637 stDF1637 pdDF1637 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1637_5 : ∀ i, i < 208 → TbOKF (4 * (-18088441 : ℤ) + 1) trDF1637 stDF1637 pdDF1637 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1637_0 : Q.Le XDF1637_0 (LwE gDF1637 UDF1637 LDF1637 ADF1637 250) := by unfold XDF1637_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_1 : Q.Le XDF1637_1 (LwS gDF1637 (UDF1637.drop 251) (LDF1637.drop 251) (ADF1637.drop 251) 251 250 XDF1637_0) := by
  unfold XDF1637_1 XDF1637_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_2 : Q.Le XDF1637_2 (LwS gDF1637 (UDF1637.drop 501) (LDF1637.drop 501) (ADF1637.drop 501) 501 250 XDF1637_1) := by
  unfold XDF1637_2 XDF1637_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_3 : Q.Le XDF1637_3 (LwS gDF1637 (UDF1637.drop 751) (LDF1637.drop 751) (ADF1637.drop 751) 751 250 XDF1637_2) := by
  unfold XDF1637_3 XDF1637_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_4 : Q.Le XDF1637_4 (LwS gDF1637 (UDF1637.drop 1001) (LDF1637.drop 1001) (ADF1637.drop 1001) 1001 250 XDF1637_3) := by
  unfold XDF1637_4 XDF1637_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_5 : Q.Le XDF1637_5 (LwS gDF1637 (UDF1637.drop 1251) (LDF1637.drop 1251) (ADF1637.drop 1251) 1251 250 XDF1637_4) := by
  unfold XDF1637_5 XDF1637_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_6 : Q.Le XDF1637_6 (LwS gDF1637 (UDF1637.drop 1501) (LDF1637.drop 1501) (ADF1637.drop 1501) 1501 250 XDF1637_5) := by
  unfold XDF1637_6 XDF1637_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_7 : Q.Le XDF1637_7 (LwS gDF1637 (UDF1637.drop 1751) (LDF1637.drop 1751) (ADF1637.drop 1751) 1751 250 XDF1637_6) := by
  unfold XDF1637_7 XDF1637_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_8 : Q.Le XDF1637_8 (LwS gDF1637 (UDF1637.drop 2001) (LDF1637.drop 2001) (ADF1637.drop 2001) 2001 250 XDF1637_7) := by
  unfold XDF1637_8 XDF1637_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_9 : Q.Le XDF1637_9 (LwS gDF1637 (UDF1637.drop 2251) (LDF1637.drop 2251) (ADF1637.drop 2251) 2251 250 XDF1637_8) := by
  unfold XDF1637_9 XDF1637_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_10 : Q.Le XDF1637_10 (LwS gDF1637 (UDF1637.drop 2501) (LDF1637.drop 2501) (ADF1637.drop 2501) 2501 250 XDF1637_9) := by
  unfold XDF1637_10 XDF1637_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_11 : Q.Le XDF1637_11 (LwS gDF1637 (UDF1637.drop 2751) (LDF1637.drop 2751) (ADF1637.drop 2751) 2751 250 XDF1637_10) := by
  unfold XDF1637_11 XDF1637_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_12 : Q.Le XDF1637_12 (LwS gDF1637 (UDF1637.drop 3001) (LDF1637.drop 3001) (ADF1637.drop 3001) 3001 250 XDF1637_11) := by
  unfold XDF1637_12 XDF1637_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_13 : Q.Le XDF1637_13 (LwS gDF1637 (UDF1637.drop 3251) (LDF1637.drop 3251) (ADF1637.drop 3251) 3251 250 XDF1637_12) := by
  unfold XDF1637_13 XDF1637_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_14 : Q.Le XDF1637_14 (LwS gDF1637 (UDF1637.drop 3501) (LDF1637.drop 3501) (ADF1637.drop 3501) 3501 250 XDF1637_13) := by
  unfold XDF1637_14 XDF1637_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_15 : Q.Le XDF1637_15 (LwS gDF1637 (UDF1637.drop 3751) (LDF1637.drop 3751) (ADF1637.drop 3751) 3751 250 XDF1637_14) := by
  unfold XDF1637_15 XDF1637_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_16 : Q.Le XDF1637_16 (LwS gDF1637 (UDF1637.drop 4001) (LDF1637.drop 4001) (ADF1637.drop 4001) 4001 250 XDF1637_15) := by
  unfold XDF1637_16 XDF1637_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_17 : Q.Le XDF1637_17 (LwS gDF1637 (UDF1637.drop 4251) (LDF1637.drop 4251) (ADF1637.drop 4251) 4251 250 XDF1637_16) := by
  unfold XDF1637_17 XDF1637_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_18 : Q.Le XDF1637_18 (LwS gDF1637 (UDF1637.drop 4501) (LDF1637.drop 4501) (ADF1637.drop 4501) 4501 250 XDF1637_17) := by
  unfold XDF1637_18 XDF1637_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_19 : Q.Le XDF1637_19 (LwS gDF1637 (UDF1637.drop 4751) (LDF1637.drop 4751) (ADF1637.drop 4751) 4751 250 XDF1637_18) := by
  unfold XDF1637_19 XDF1637_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_20 : Q.Le XDF1637_20 (LwS gDF1637 (UDF1637.drop 5001) (LDF1637.drop 5001) (ADF1637.drop 5001) 5001 250 XDF1637_19) := by
  unfold XDF1637_20 XDF1637_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_21 : Q.Le XDF1637_21 (LwS gDF1637 (UDF1637.drop 5251) (LDF1637.drop 5251) (ADF1637.drop 5251) 5251 250 XDF1637_20) := by
  unfold XDF1637_21 XDF1637_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_22 : Q.Le XDF1637_22 (LwS gDF1637 (UDF1637.drop 5501) (LDF1637.drop 5501) (ADF1637.drop 5501) 5501 250 XDF1637_21) := by
  unfold XDF1637_22 XDF1637_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_23 : Q.Le XDF1637_23 (LwS gDF1637 (UDF1637.drop 5751) (LDF1637.drop 5751) (ADF1637.drop 5751) 5751 250 XDF1637_22) := by
  unfold XDF1637_23 XDF1637_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_24 : Q.Le XDF1637_24 (LwS gDF1637 (UDF1637.drop 6001) (LDF1637.drop 6001) (ADF1637.drop 6001) 6001 250 XDF1637_23) := by
  unfold XDF1637_24 XDF1637_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_25 : Q.Le XDF1637_25 (LwS gDF1637 (UDF1637.drop 6251) (LDF1637.drop 6251) (ADF1637.drop 6251) 6251 250 XDF1637_24) := by
  unfold XDF1637_25 XDF1637_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_26 : Q.Le XDF1637_26 (LwS gDF1637 (UDF1637.drop 6501) (LDF1637.drop 6501) (ADF1637.drop 6501) 6501 250 XDF1637_25) := by
  unfold XDF1637_26 XDF1637_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_27 : Q.Le XDF1637_27 (LwS gDF1637 (UDF1637.drop 6751) (LDF1637.drop 6751) (ADF1637.drop 6751) 6751 250 XDF1637_26) := by
  unfold XDF1637_27 XDF1637_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_28 : Q.Le XDF1637_28 (LwS gDF1637 (UDF1637.drop 7001) (LDF1637.drop 7001) (ADF1637.drop 7001) 7001 250 XDF1637_27) := by
  unfold XDF1637_28 XDF1637_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_29 : Q.Le XDF1637_29 (LwS gDF1637 (UDF1637.drop 7251) (LDF1637.drop 7251) (ADF1637.drop 7251) 7251 250 XDF1637_28) := by
  unfold XDF1637_29 XDF1637_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_30 : Q.Le XDF1637_30 (LwS gDF1637 (UDF1637.drop 7501) (LDF1637.drop 7501) (ADF1637.drop 7501) 7501 250 XDF1637_29) := by
  unfold XDF1637_30 XDF1637_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_31 : Q.Le XDF1637_31 (LwS gDF1637 (UDF1637.drop 7751) (LDF1637.drop 7751) (ADF1637.drop 7751) 7751 250 XDF1637_30) := by
  unfold XDF1637_31 XDF1637_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_32 : Q.Le XDF1637_32 (LwS gDF1637 (UDF1637.drop 8001) (LDF1637.drop 8001) (ADF1637.drop 8001) 8001 250 XDF1637_31) := by
  unfold XDF1637_32 XDF1637_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_33 : Q.Le XDF1637_33 (LwS gDF1637 (UDF1637.drop 8251) (LDF1637.drop 8251) (ADF1637.drop 8251) 8251 250 XDF1637_32) := by
  unfold XDF1637_33 XDF1637_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_34 : Q.Le XDF1637_34 (LwS gDF1637 (UDF1637.drop 8501) (LDF1637.drop 8501) (ADF1637.drop 8501) 8501 250 XDF1637_33) := by
  unfold XDF1637_34 XDF1637_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_35 : Q.Le XDF1637_35 (LwS gDF1637 (UDF1637.drop 8751) (LDF1637.drop 8751) (ADF1637.drop 8751) 8751 250 XDF1637_34) := by
  unfold XDF1637_35 XDF1637_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_36 : Q.Le XDF1637_36 (LwS gDF1637 (UDF1637.drop 9001) (LDF1637.drop 9001) (ADF1637.drop 9001) 9001 250 XDF1637_35) := by
  unfold XDF1637_36 XDF1637_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_37 : Q.Le XDF1637_37 (LwS gDF1637 (UDF1637.drop 9251) (LDF1637.drop 9251) (ADF1637.drop 9251) 9251 250 XDF1637_36) := by
  unfold XDF1637_37 XDF1637_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_38 : Q.Le XDF1637_38 (LwS gDF1637 (UDF1637.drop 9501) (LDF1637.drop 9501) (ADF1637.drop 9501) 9501 250 XDF1637_37) := by
  unfold XDF1637_38 XDF1637_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_39 : Q.Le XDF1637_39 (LwS gDF1637 (UDF1637.drop 9751) (LDF1637.drop 9751) (ADF1637.drop 9751) 9751 250 XDF1637_38) := by
  unfold XDF1637_39 XDF1637_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1637_40 : Q.Le XDF1637_40 (LwS gDF1637 (UDF1637.drop 10001) (LDF1637.drop 10001) (ADF1637.drop 10001) 10001 207 XDF1637_39) := by
  unfold XDF1637_40 XDF1637_39; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
