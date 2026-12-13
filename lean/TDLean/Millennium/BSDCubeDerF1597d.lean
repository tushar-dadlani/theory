/-
  TDLean.Millennium.BSDCubeDerF1597d -- kernel checks `htbDF1597_2` … `lwFDF1597_39` of `BSDCubeDerF1597` (generated; see `BSDCubeDerF1597`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1597a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1597_2 : ∀ i, i < 2000 → TbOKF (4 * (-17215261 : ℤ) + 1) trDF1597 stDF1597 pdDF1597 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1597_3 : ∀ i, i < 2000 → TbOKF (4 * (-17215261 : ℤ) + 1) trDF1597 stDF1597 pdDF1597 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1597_4 : ∀ i, i < 1958 → TbOKF (4 * (-17215261 : ℤ) + 1) trDF1597 stDF1597 pdDF1597 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1597_0 : Q.Le XDF1597_0 (LwE gDF1597 UDF1597 LDF1597 ADF1597 250) := by unfold XDF1597_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_1 : Q.Le XDF1597_1 (LwS gDF1597 (UDF1597.drop 251) (LDF1597.drop 251) (ADF1597.drop 251) 251 250 XDF1597_0) := by
  unfold XDF1597_1 XDF1597_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_2 : Q.Le XDF1597_2 (LwS gDF1597 (UDF1597.drop 501) (LDF1597.drop 501) (ADF1597.drop 501) 501 250 XDF1597_1) := by
  unfold XDF1597_2 XDF1597_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_3 : Q.Le XDF1597_3 (LwS gDF1597 (UDF1597.drop 751) (LDF1597.drop 751) (ADF1597.drop 751) 751 250 XDF1597_2) := by
  unfold XDF1597_3 XDF1597_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_4 : Q.Le XDF1597_4 (LwS gDF1597 (UDF1597.drop 1001) (LDF1597.drop 1001) (ADF1597.drop 1001) 1001 250 XDF1597_3) := by
  unfold XDF1597_4 XDF1597_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_5 : Q.Le XDF1597_5 (LwS gDF1597 (UDF1597.drop 1251) (LDF1597.drop 1251) (ADF1597.drop 1251) 1251 250 XDF1597_4) := by
  unfold XDF1597_5 XDF1597_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_6 : Q.Le XDF1597_6 (LwS gDF1597 (UDF1597.drop 1501) (LDF1597.drop 1501) (ADF1597.drop 1501) 1501 250 XDF1597_5) := by
  unfold XDF1597_6 XDF1597_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_7 : Q.Le XDF1597_7 (LwS gDF1597 (UDF1597.drop 1751) (LDF1597.drop 1751) (ADF1597.drop 1751) 1751 250 XDF1597_6) := by
  unfold XDF1597_7 XDF1597_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_8 : Q.Le XDF1597_8 (LwS gDF1597 (UDF1597.drop 2001) (LDF1597.drop 2001) (ADF1597.drop 2001) 2001 250 XDF1597_7) := by
  unfold XDF1597_8 XDF1597_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_9 : Q.Le XDF1597_9 (LwS gDF1597 (UDF1597.drop 2251) (LDF1597.drop 2251) (ADF1597.drop 2251) 2251 250 XDF1597_8) := by
  unfold XDF1597_9 XDF1597_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_10 : Q.Le XDF1597_10 (LwS gDF1597 (UDF1597.drop 2501) (LDF1597.drop 2501) (ADF1597.drop 2501) 2501 250 XDF1597_9) := by
  unfold XDF1597_10 XDF1597_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_11 : Q.Le XDF1597_11 (LwS gDF1597 (UDF1597.drop 2751) (LDF1597.drop 2751) (ADF1597.drop 2751) 2751 250 XDF1597_10) := by
  unfold XDF1597_11 XDF1597_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_12 : Q.Le XDF1597_12 (LwS gDF1597 (UDF1597.drop 3001) (LDF1597.drop 3001) (ADF1597.drop 3001) 3001 250 XDF1597_11) := by
  unfold XDF1597_12 XDF1597_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_13 : Q.Le XDF1597_13 (LwS gDF1597 (UDF1597.drop 3251) (LDF1597.drop 3251) (ADF1597.drop 3251) 3251 250 XDF1597_12) := by
  unfold XDF1597_13 XDF1597_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_14 : Q.Le XDF1597_14 (LwS gDF1597 (UDF1597.drop 3501) (LDF1597.drop 3501) (ADF1597.drop 3501) 3501 250 XDF1597_13) := by
  unfold XDF1597_14 XDF1597_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_15 : Q.Le XDF1597_15 (LwS gDF1597 (UDF1597.drop 3751) (LDF1597.drop 3751) (ADF1597.drop 3751) 3751 250 XDF1597_14) := by
  unfold XDF1597_15 XDF1597_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_16 : Q.Le XDF1597_16 (LwS gDF1597 (UDF1597.drop 4001) (LDF1597.drop 4001) (ADF1597.drop 4001) 4001 250 XDF1597_15) := by
  unfold XDF1597_16 XDF1597_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_17 : Q.Le XDF1597_17 (LwS gDF1597 (UDF1597.drop 4251) (LDF1597.drop 4251) (ADF1597.drop 4251) 4251 250 XDF1597_16) := by
  unfold XDF1597_17 XDF1597_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_18 : Q.Le XDF1597_18 (LwS gDF1597 (UDF1597.drop 4501) (LDF1597.drop 4501) (ADF1597.drop 4501) 4501 250 XDF1597_17) := by
  unfold XDF1597_18 XDF1597_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_19 : Q.Le XDF1597_19 (LwS gDF1597 (UDF1597.drop 4751) (LDF1597.drop 4751) (ADF1597.drop 4751) 4751 250 XDF1597_18) := by
  unfold XDF1597_19 XDF1597_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_20 : Q.Le XDF1597_20 (LwS gDF1597 (UDF1597.drop 5001) (LDF1597.drop 5001) (ADF1597.drop 5001) 5001 250 XDF1597_19) := by
  unfold XDF1597_20 XDF1597_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_21 : Q.Le XDF1597_21 (LwS gDF1597 (UDF1597.drop 5251) (LDF1597.drop 5251) (ADF1597.drop 5251) 5251 250 XDF1597_20) := by
  unfold XDF1597_21 XDF1597_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_22 : Q.Le XDF1597_22 (LwS gDF1597 (UDF1597.drop 5501) (LDF1597.drop 5501) (ADF1597.drop 5501) 5501 250 XDF1597_21) := by
  unfold XDF1597_22 XDF1597_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_23 : Q.Le XDF1597_23 (LwS gDF1597 (UDF1597.drop 5751) (LDF1597.drop 5751) (ADF1597.drop 5751) 5751 250 XDF1597_22) := by
  unfold XDF1597_23 XDF1597_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_24 : Q.Le XDF1597_24 (LwS gDF1597 (UDF1597.drop 6001) (LDF1597.drop 6001) (ADF1597.drop 6001) 6001 250 XDF1597_23) := by
  unfold XDF1597_24 XDF1597_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_25 : Q.Le XDF1597_25 (LwS gDF1597 (UDF1597.drop 6251) (LDF1597.drop 6251) (ADF1597.drop 6251) 6251 250 XDF1597_24) := by
  unfold XDF1597_25 XDF1597_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_26 : Q.Le XDF1597_26 (LwS gDF1597 (UDF1597.drop 6501) (LDF1597.drop 6501) (ADF1597.drop 6501) 6501 250 XDF1597_25) := by
  unfold XDF1597_26 XDF1597_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_27 : Q.Le XDF1597_27 (LwS gDF1597 (UDF1597.drop 6751) (LDF1597.drop 6751) (ADF1597.drop 6751) 6751 250 XDF1597_26) := by
  unfold XDF1597_27 XDF1597_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_28 : Q.Le XDF1597_28 (LwS gDF1597 (UDF1597.drop 7001) (LDF1597.drop 7001) (ADF1597.drop 7001) 7001 250 XDF1597_27) := by
  unfold XDF1597_28 XDF1597_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_29 : Q.Le XDF1597_29 (LwS gDF1597 (UDF1597.drop 7251) (LDF1597.drop 7251) (ADF1597.drop 7251) 7251 250 XDF1597_28) := by
  unfold XDF1597_29 XDF1597_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_30 : Q.Le XDF1597_30 (LwS gDF1597 (UDF1597.drop 7501) (LDF1597.drop 7501) (ADF1597.drop 7501) 7501 250 XDF1597_29) := by
  unfold XDF1597_30 XDF1597_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_31 : Q.Le XDF1597_31 (LwS gDF1597 (UDF1597.drop 7751) (LDF1597.drop 7751) (ADF1597.drop 7751) 7751 250 XDF1597_30) := by
  unfold XDF1597_31 XDF1597_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_32 : Q.Le XDF1597_32 (LwS gDF1597 (UDF1597.drop 8001) (LDF1597.drop 8001) (ADF1597.drop 8001) 8001 250 XDF1597_31) := by
  unfold XDF1597_32 XDF1597_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_33 : Q.Le XDF1597_33 (LwS gDF1597 (UDF1597.drop 8251) (LDF1597.drop 8251) (ADF1597.drop 8251) 8251 250 XDF1597_32) := by
  unfold XDF1597_33 XDF1597_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_34 : Q.Le XDF1597_34 (LwS gDF1597 (UDF1597.drop 8501) (LDF1597.drop 8501) (ADF1597.drop 8501) 8501 250 XDF1597_33) := by
  unfold XDF1597_34 XDF1597_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_35 : Q.Le XDF1597_35 (LwS gDF1597 (UDF1597.drop 8751) (LDF1597.drop 8751) (ADF1597.drop 8751) 8751 250 XDF1597_34) := by
  unfold XDF1597_35 XDF1597_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_36 : Q.Le XDF1597_36 (LwS gDF1597 (UDF1597.drop 9001) (LDF1597.drop 9001) (ADF1597.drop 9001) 9001 250 XDF1597_35) := by
  unfold XDF1597_36 XDF1597_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_37 : Q.Le XDF1597_37 (LwS gDF1597 (UDF1597.drop 9251) (LDF1597.drop 9251) (ADF1597.drop 9251) 9251 250 XDF1597_36) := by
  unfold XDF1597_37 XDF1597_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_38 : Q.Le XDF1597_38 (LwS gDF1597 (UDF1597.drop 9501) (LDF1597.drop 9501) (ADF1597.drop 9501) 9501 250 XDF1597_37) := by
  unfold XDF1597_38 XDF1597_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1597_39 : Q.Le XDF1597_39 (LwS gDF1597 (UDF1597.drop 9751) (LDF1597.drop 9751) (ADF1597.drop 9751) 9751 207 XDF1597_38) := by
  unfold XDF1597_39 XDF1597_38; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
