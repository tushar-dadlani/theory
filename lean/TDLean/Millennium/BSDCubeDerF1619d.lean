/-
  TDLean.Millennium.BSDCubeDerF1619d -- kernel checks `htbDF1619_2` … `lwFDF1619_40` of `BSDCubeDerF1619` (generated; see `BSDCubeDerF1619`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1619a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1619_2 : ∀ i, i < 2000 → TbOKF (4 * (-17692837 : ℤ) + 1) trDF1619 stDF1619 pdDF1619 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1619_3 : ∀ i, i < 2000 → TbOKF (4 * (-17692837 : ℤ) + 1) trDF1619 stDF1619 pdDF1619 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1619_4 : ∀ i, i < 2000 → TbOKF (4 * (-17692837 : ℤ) + 1) trDF1619 stDF1619 pdDF1619 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1619_5 : ∀ i, i < 96 → TbOKF (4 * (-17692837 : ℤ) + 1) trDF1619 stDF1619 pdDF1619 (10000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1619_0 : Q.Le XDF1619_0 (LwE gDF1619 UDF1619 LDF1619 ADF1619 250) := by unfold XDF1619_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_1 : Q.Le XDF1619_1 (LwS gDF1619 (UDF1619.drop 251) (LDF1619.drop 251) (ADF1619.drop 251) 251 250 XDF1619_0) := by
  unfold XDF1619_1 XDF1619_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_2 : Q.Le XDF1619_2 (LwS gDF1619 (UDF1619.drop 501) (LDF1619.drop 501) (ADF1619.drop 501) 501 250 XDF1619_1) := by
  unfold XDF1619_2 XDF1619_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_3 : Q.Le XDF1619_3 (LwS gDF1619 (UDF1619.drop 751) (LDF1619.drop 751) (ADF1619.drop 751) 751 250 XDF1619_2) := by
  unfold XDF1619_3 XDF1619_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_4 : Q.Le XDF1619_4 (LwS gDF1619 (UDF1619.drop 1001) (LDF1619.drop 1001) (ADF1619.drop 1001) 1001 250 XDF1619_3) := by
  unfold XDF1619_4 XDF1619_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_5 : Q.Le XDF1619_5 (LwS gDF1619 (UDF1619.drop 1251) (LDF1619.drop 1251) (ADF1619.drop 1251) 1251 250 XDF1619_4) := by
  unfold XDF1619_5 XDF1619_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_6 : Q.Le XDF1619_6 (LwS gDF1619 (UDF1619.drop 1501) (LDF1619.drop 1501) (ADF1619.drop 1501) 1501 250 XDF1619_5) := by
  unfold XDF1619_6 XDF1619_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_7 : Q.Le XDF1619_7 (LwS gDF1619 (UDF1619.drop 1751) (LDF1619.drop 1751) (ADF1619.drop 1751) 1751 250 XDF1619_6) := by
  unfold XDF1619_7 XDF1619_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_8 : Q.Le XDF1619_8 (LwS gDF1619 (UDF1619.drop 2001) (LDF1619.drop 2001) (ADF1619.drop 2001) 2001 250 XDF1619_7) := by
  unfold XDF1619_8 XDF1619_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_9 : Q.Le XDF1619_9 (LwS gDF1619 (UDF1619.drop 2251) (LDF1619.drop 2251) (ADF1619.drop 2251) 2251 250 XDF1619_8) := by
  unfold XDF1619_9 XDF1619_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_10 : Q.Le XDF1619_10 (LwS gDF1619 (UDF1619.drop 2501) (LDF1619.drop 2501) (ADF1619.drop 2501) 2501 250 XDF1619_9) := by
  unfold XDF1619_10 XDF1619_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_11 : Q.Le XDF1619_11 (LwS gDF1619 (UDF1619.drop 2751) (LDF1619.drop 2751) (ADF1619.drop 2751) 2751 250 XDF1619_10) := by
  unfold XDF1619_11 XDF1619_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_12 : Q.Le XDF1619_12 (LwS gDF1619 (UDF1619.drop 3001) (LDF1619.drop 3001) (ADF1619.drop 3001) 3001 250 XDF1619_11) := by
  unfold XDF1619_12 XDF1619_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_13 : Q.Le XDF1619_13 (LwS gDF1619 (UDF1619.drop 3251) (LDF1619.drop 3251) (ADF1619.drop 3251) 3251 250 XDF1619_12) := by
  unfold XDF1619_13 XDF1619_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_14 : Q.Le XDF1619_14 (LwS gDF1619 (UDF1619.drop 3501) (LDF1619.drop 3501) (ADF1619.drop 3501) 3501 250 XDF1619_13) := by
  unfold XDF1619_14 XDF1619_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_15 : Q.Le XDF1619_15 (LwS gDF1619 (UDF1619.drop 3751) (LDF1619.drop 3751) (ADF1619.drop 3751) 3751 250 XDF1619_14) := by
  unfold XDF1619_15 XDF1619_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_16 : Q.Le XDF1619_16 (LwS gDF1619 (UDF1619.drop 4001) (LDF1619.drop 4001) (ADF1619.drop 4001) 4001 250 XDF1619_15) := by
  unfold XDF1619_16 XDF1619_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_17 : Q.Le XDF1619_17 (LwS gDF1619 (UDF1619.drop 4251) (LDF1619.drop 4251) (ADF1619.drop 4251) 4251 250 XDF1619_16) := by
  unfold XDF1619_17 XDF1619_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_18 : Q.Le XDF1619_18 (LwS gDF1619 (UDF1619.drop 4501) (LDF1619.drop 4501) (ADF1619.drop 4501) 4501 250 XDF1619_17) := by
  unfold XDF1619_18 XDF1619_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_19 : Q.Le XDF1619_19 (LwS gDF1619 (UDF1619.drop 4751) (LDF1619.drop 4751) (ADF1619.drop 4751) 4751 250 XDF1619_18) := by
  unfold XDF1619_19 XDF1619_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_20 : Q.Le XDF1619_20 (LwS gDF1619 (UDF1619.drop 5001) (LDF1619.drop 5001) (ADF1619.drop 5001) 5001 250 XDF1619_19) := by
  unfold XDF1619_20 XDF1619_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_21 : Q.Le XDF1619_21 (LwS gDF1619 (UDF1619.drop 5251) (LDF1619.drop 5251) (ADF1619.drop 5251) 5251 250 XDF1619_20) := by
  unfold XDF1619_21 XDF1619_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_22 : Q.Le XDF1619_22 (LwS gDF1619 (UDF1619.drop 5501) (LDF1619.drop 5501) (ADF1619.drop 5501) 5501 250 XDF1619_21) := by
  unfold XDF1619_22 XDF1619_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_23 : Q.Le XDF1619_23 (LwS gDF1619 (UDF1619.drop 5751) (LDF1619.drop 5751) (ADF1619.drop 5751) 5751 250 XDF1619_22) := by
  unfold XDF1619_23 XDF1619_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_24 : Q.Le XDF1619_24 (LwS gDF1619 (UDF1619.drop 6001) (LDF1619.drop 6001) (ADF1619.drop 6001) 6001 250 XDF1619_23) := by
  unfold XDF1619_24 XDF1619_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_25 : Q.Le XDF1619_25 (LwS gDF1619 (UDF1619.drop 6251) (LDF1619.drop 6251) (ADF1619.drop 6251) 6251 250 XDF1619_24) := by
  unfold XDF1619_25 XDF1619_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_26 : Q.Le XDF1619_26 (LwS gDF1619 (UDF1619.drop 6501) (LDF1619.drop 6501) (ADF1619.drop 6501) 6501 250 XDF1619_25) := by
  unfold XDF1619_26 XDF1619_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_27 : Q.Le XDF1619_27 (LwS gDF1619 (UDF1619.drop 6751) (LDF1619.drop 6751) (ADF1619.drop 6751) 6751 250 XDF1619_26) := by
  unfold XDF1619_27 XDF1619_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_28 : Q.Le XDF1619_28 (LwS gDF1619 (UDF1619.drop 7001) (LDF1619.drop 7001) (ADF1619.drop 7001) 7001 250 XDF1619_27) := by
  unfold XDF1619_28 XDF1619_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_29 : Q.Le XDF1619_29 (LwS gDF1619 (UDF1619.drop 7251) (LDF1619.drop 7251) (ADF1619.drop 7251) 7251 250 XDF1619_28) := by
  unfold XDF1619_29 XDF1619_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_30 : Q.Le XDF1619_30 (LwS gDF1619 (UDF1619.drop 7501) (LDF1619.drop 7501) (ADF1619.drop 7501) 7501 250 XDF1619_29) := by
  unfold XDF1619_30 XDF1619_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_31 : Q.Le XDF1619_31 (LwS gDF1619 (UDF1619.drop 7751) (LDF1619.drop 7751) (ADF1619.drop 7751) 7751 250 XDF1619_30) := by
  unfold XDF1619_31 XDF1619_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_32 : Q.Le XDF1619_32 (LwS gDF1619 (UDF1619.drop 8001) (LDF1619.drop 8001) (ADF1619.drop 8001) 8001 250 XDF1619_31) := by
  unfold XDF1619_32 XDF1619_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_33 : Q.Le XDF1619_33 (LwS gDF1619 (UDF1619.drop 8251) (LDF1619.drop 8251) (ADF1619.drop 8251) 8251 250 XDF1619_32) := by
  unfold XDF1619_33 XDF1619_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_34 : Q.Le XDF1619_34 (LwS gDF1619 (UDF1619.drop 8501) (LDF1619.drop 8501) (ADF1619.drop 8501) 8501 250 XDF1619_33) := by
  unfold XDF1619_34 XDF1619_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_35 : Q.Le XDF1619_35 (LwS gDF1619 (UDF1619.drop 8751) (LDF1619.drop 8751) (ADF1619.drop 8751) 8751 250 XDF1619_34) := by
  unfold XDF1619_35 XDF1619_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_36 : Q.Le XDF1619_36 (LwS gDF1619 (UDF1619.drop 9001) (LDF1619.drop 9001) (ADF1619.drop 9001) 9001 250 XDF1619_35) := by
  unfold XDF1619_36 XDF1619_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_37 : Q.Le XDF1619_37 (LwS gDF1619 (UDF1619.drop 9251) (LDF1619.drop 9251) (ADF1619.drop 9251) 9251 250 XDF1619_36) := by
  unfold XDF1619_37 XDF1619_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_38 : Q.Le XDF1619_38 (LwS gDF1619 (UDF1619.drop 9501) (LDF1619.drop 9501) (ADF1619.drop 9501) 9501 250 XDF1619_37) := by
  unfold XDF1619_38 XDF1619_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_39 : Q.Le XDF1619_39 (LwS gDF1619 (UDF1619.drop 9751) (LDF1619.drop 9751) (ADF1619.drop 9751) 9751 250 XDF1619_38) := by
  unfold XDF1619_39 XDF1619_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1619_40 : Q.Le XDF1619_40 (LwS gDF1619 (UDF1619.drop 10001) (LDF1619.drop 10001) (ADF1619.drop 10001) 10001 95 XDF1619_39) := by
  unfold XDF1619_40 XDF1619_39; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
