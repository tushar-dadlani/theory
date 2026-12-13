/-
  TDLean.Millennium.BSDCubeDerF1741d -- kernel checks `htbDF1741_2` … `lwFDF1741_39` of `BSDCubeDerF1741` (generated; see `BSDCubeDerF1741`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1741a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem htbDF1741_2 : ∀ i, i < 2000 → TbOKF (4 * (-20459797 : ℤ) + 1) trDF1741 stDF1741 pdDF1741 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1741_3 : ∀ i, i < 2000 → TbOKF (4 * (-20459797 : ℤ) + 1) trDF1741 stDF1741 pdDF1741 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1741_4 : ∀ i, i < 1952 → TbOKF (4 * (-20459797 : ℤ) + 1) trDF1741 stDF1741 pdDF1741 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1741_0 : Q.Le XDF1741_0 (LwE gDF1741 UDF1741 LDF1741 ADF1741 250) := by unfold XDF1741_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_1 : Q.Le XDF1741_1 (LwS gDF1741 (UDF1741.drop 251) (LDF1741.drop 251) (ADF1741.drop 251) 251 250 XDF1741_0) := by
  unfold XDF1741_1 XDF1741_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_2 : Q.Le XDF1741_2 (LwS gDF1741 (UDF1741.drop 501) (LDF1741.drop 501) (ADF1741.drop 501) 501 250 XDF1741_1) := by
  unfold XDF1741_2 XDF1741_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_3 : Q.Le XDF1741_3 (LwS gDF1741 (UDF1741.drop 751) (LDF1741.drop 751) (ADF1741.drop 751) 751 250 XDF1741_2) := by
  unfold XDF1741_3 XDF1741_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_4 : Q.Le XDF1741_4 (LwS gDF1741 (UDF1741.drop 1001) (LDF1741.drop 1001) (ADF1741.drop 1001) 1001 250 XDF1741_3) := by
  unfold XDF1741_4 XDF1741_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_5 : Q.Le XDF1741_5 (LwS gDF1741 (UDF1741.drop 1251) (LDF1741.drop 1251) (ADF1741.drop 1251) 1251 250 XDF1741_4) := by
  unfold XDF1741_5 XDF1741_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_6 : Q.Le XDF1741_6 (LwS gDF1741 (UDF1741.drop 1501) (LDF1741.drop 1501) (ADF1741.drop 1501) 1501 250 XDF1741_5) := by
  unfold XDF1741_6 XDF1741_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_7 : Q.Le XDF1741_7 (LwS gDF1741 (UDF1741.drop 1751) (LDF1741.drop 1751) (ADF1741.drop 1751) 1751 250 XDF1741_6) := by
  unfold XDF1741_7 XDF1741_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_8 : Q.Le XDF1741_8 (LwS gDF1741 (UDF1741.drop 2001) (LDF1741.drop 2001) (ADF1741.drop 2001) 2001 250 XDF1741_7) := by
  unfold XDF1741_8 XDF1741_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_9 : Q.Le XDF1741_9 (LwS gDF1741 (UDF1741.drop 2251) (LDF1741.drop 2251) (ADF1741.drop 2251) 2251 250 XDF1741_8) := by
  unfold XDF1741_9 XDF1741_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_10 : Q.Le XDF1741_10 (LwS gDF1741 (UDF1741.drop 2501) (LDF1741.drop 2501) (ADF1741.drop 2501) 2501 250 XDF1741_9) := by
  unfold XDF1741_10 XDF1741_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_11 : Q.Le XDF1741_11 (LwS gDF1741 (UDF1741.drop 2751) (LDF1741.drop 2751) (ADF1741.drop 2751) 2751 250 XDF1741_10) := by
  unfold XDF1741_11 XDF1741_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_12 : Q.Le XDF1741_12 (LwS gDF1741 (UDF1741.drop 3001) (LDF1741.drop 3001) (ADF1741.drop 3001) 3001 250 XDF1741_11) := by
  unfold XDF1741_12 XDF1741_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_13 : Q.Le XDF1741_13 (LwS gDF1741 (UDF1741.drop 3251) (LDF1741.drop 3251) (ADF1741.drop 3251) 3251 250 XDF1741_12) := by
  unfold XDF1741_13 XDF1741_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_14 : Q.Le XDF1741_14 (LwS gDF1741 (UDF1741.drop 3501) (LDF1741.drop 3501) (ADF1741.drop 3501) 3501 250 XDF1741_13) := by
  unfold XDF1741_14 XDF1741_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_15 : Q.Le XDF1741_15 (LwS gDF1741 (UDF1741.drop 3751) (LDF1741.drop 3751) (ADF1741.drop 3751) 3751 250 XDF1741_14) := by
  unfold XDF1741_15 XDF1741_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_16 : Q.Le XDF1741_16 (LwS gDF1741 (UDF1741.drop 4001) (LDF1741.drop 4001) (ADF1741.drop 4001) 4001 250 XDF1741_15) := by
  unfold XDF1741_16 XDF1741_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_17 : Q.Le XDF1741_17 (LwS gDF1741 (UDF1741.drop 4251) (LDF1741.drop 4251) (ADF1741.drop 4251) 4251 250 XDF1741_16) := by
  unfold XDF1741_17 XDF1741_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_18 : Q.Le XDF1741_18 (LwS gDF1741 (UDF1741.drop 4501) (LDF1741.drop 4501) (ADF1741.drop 4501) 4501 250 XDF1741_17) := by
  unfold XDF1741_18 XDF1741_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_19 : Q.Le XDF1741_19 (LwS gDF1741 (UDF1741.drop 4751) (LDF1741.drop 4751) (ADF1741.drop 4751) 4751 250 XDF1741_18) := by
  unfold XDF1741_19 XDF1741_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_20 : Q.Le XDF1741_20 (LwS gDF1741 (UDF1741.drop 5001) (LDF1741.drop 5001) (ADF1741.drop 5001) 5001 250 XDF1741_19) := by
  unfold XDF1741_20 XDF1741_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_21 : Q.Le XDF1741_21 (LwS gDF1741 (UDF1741.drop 5251) (LDF1741.drop 5251) (ADF1741.drop 5251) 5251 250 XDF1741_20) := by
  unfold XDF1741_21 XDF1741_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_22 : Q.Le XDF1741_22 (LwS gDF1741 (UDF1741.drop 5501) (LDF1741.drop 5501) (ADF1741.drop 5501) 5501 250 XDF1741_21) := by
  unfold XDF1741_22 XDF1741_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_23 : Q.Le XDF1741_23 (LwS gDF1741 (UDF1741.drop 5751) (LDF1741.drop 5751) (ADF1741.drop 5751) 5751 250 XDF1741_22) := by
  unfold XDF1741_23 XDF1741_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_24 : Q.Le XDF1741_24 (LwS gDF1741 (UDF1741.drop 6001) (LDF1741.drop 6001) (ADF1741.drop 6001) 6001 250 XDF1741_23) := by
  unfold XDF1741_24 XDF1741_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_25 : Q.Le XDF1741_25 (LwS gDF1741 (UDF1741.drop 6251) (LDF1741.drop 6251) (ADF1741.drop 6251) 6251 250 XDF1741_24) := by
  unfold XDF1741_25 XDF1741_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_26 : Q.Le XDF1741_26 (LwS gDF1741 (UDF1741.drop 6501) (LDF1741.drop 6501) (ADF1741.drop 6501) 6501 250 XDF1741_25) := by
  unfold XDF1741_26 XDF1741_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_27 : Q.Le XDF1741_27 (LwS gDF1741 (UDF1741.drop 6751) (LDF1741.drop 6751) (ADF1741.drop 6751) 6751 250 XDF1741_26) := by
  unfold XDF1741_27 XDF1741_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_28 : Q.Le XDF1741_28 (LwS gDF1741 (UDF1741.drop 7001) (LDF1741.drop 7001) (ADF1741.drop 7001) 7001 250 XDF1741_27) := by
  unfold XDF1741_28 XDF1741_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_29 : Q.Le XDF1741_29 (LwS gDF1741 (UDF1741.drop 7251) (LDF1741.drop 7251) (ADF1741.drop 7251) 7251 250 XDF1741_28) := by
  unfold XDF1741_29 XDF1741_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_30 : Q.Le XDF1741_30 (LwS gDF1741 (UDF1741.drop 7501) (LDF1741.drop 7501) (ADF1741.drop 7501) 7501 250 XDF1741_29) := by
  unfold XDF1741_30 XDF1741_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_31 : Q.Le XDF1741_31 (LwS gDF1741 (UDF1741.drop 7751) (LDF1741.drop 7751) (ADF1741.drop 7751) 7751 250 XDF1741_30) := by
  unfold XDF1741_31 XDF1741_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_32 : Q.Le XDF1741_32 (LwS gDF1741 (UDF1741.drop 8001) (LDF1741.drop 8001) (ADF1741.drop 8001) 8001 250 XDF1741_31) := by
  unfold XDF1741_32 XDF1741_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_33 : Q.Le XDF1741_33 (LwS gDF1741 (UDF1741.drop 8251) (LDF1741.drop 8251) (ADF1741.drop 8251) 8251 250 XDF1741_32) := by
  unfold XDF1741_33 XDF1741_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_34 : Q.Le XDF1741_34 (LwS gDF1741 (UDF1741.drop 8501) (LDF1741.drop 8501) (ADF1741.drop 8501) 8501 250 XDF1741_33) := by
  unfold XDF1741_34 XDF1741_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_35 : Q.Le XDF1741_35 (LwS gDF1741 (UDF1741.drop 8751) (LDF1741.drop 8751) (ADF1741.drop 8751) 8751 250 XDF1741_34) := by
  unfold XDF1741_35 XDF1741_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_36 : Q.Le XDF1741_36 (LwS gDF1741 (UDF1741.drop 9001) (LDF1741.drop 9001) (ADF1741.drop 9001) 9001 250 XDF1741_35) := by
  unfold XDF1741_36 XDF1741_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_37 : Q.Le XDF1741_37 (LwS gDF1741 (UDF1741.drop 9251) (LDF1741.drop 9251) (ADF1741.drop 9251) 9251 250 XDF1741_36) := by
  unfold XDF1741_37 XDF1741_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_38 : Q.Le XDF1741_38 (LwS gDF1741 (UDF1741.drop 9501) (LDF1741.drop 9501) (ADF1741.drop 9501) 9501 250 XDF1741_37) := by
  unfold XDF1741_38 XDF1741_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1741_39 : Q.Le XDF1741_39 (LwS gDF1741 (UDF1741.drop 9751) (LDF1741.drop 9751) (ADF1741.drop 9751) 9751 201 XDF1741_38) := by
  unfold XDF1741_39 XDF1741_38; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
