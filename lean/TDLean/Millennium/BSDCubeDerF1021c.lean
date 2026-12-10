/-
  TDLean.Millennium.BSDCubeDerF1021c -- kernel checks `lwFDF1021_7` … `lwFDF1021_23` of `BSDCubeDerF1021` (generated; see `BSDCubeDerF1021`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1021a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1021_7 : Q.Le XDF1021_7 (LwS gDF1021 (UDF1021.drop 1751) (LDF1021.drop 1751) (ADF1021.drop 1751) 1751 250 XDF1021_6) := by
  unfold XDF1021_7 XDF1021_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_8 : Q.Le XDF1021_8 (LwS gDF1021 (UDF1021.drop 2001) (LDF1021.drop 2001) (ADF1021.drop 2001) 2001 250 XDF1021_7) := by
  unfold XDF1021_8 XDF1021_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_9 : Q.Le XDF1021_9 (LwS gDF1021 (UDF1021.drop 2251) (LDF1021.drop 2251) (ADF1021.drop 2251) 2251 250 XDF1021_8) := by
  unfold XDF1021_9 XDF1021_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_10 : Q.Le XDF1021_10 (LwS gDF1021 (UDF1021.drop 2501) (LDF1021.drop 2501) (ADF1021.drop 2501) 2501 250 XDF1021_9) := by
  unfold XDF1021_10 XDF1021_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_11 : Q.Le XDF1021_11 (LwS gDF1021 (UDF1021.drop 2751) (LDF1021.drop 2751) (ADF1021.drop 2751) 2751 250 XDF1021_10) := by
  unfold XDF1021_11 XDF1021_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_12 : Q.Le XDF1021_12 (LwS gDF1021 (UDF1021.drop 3001) (LDF1021.drop 3001) (ADF1021.drop 3001) 3001 250 XDF1021_11) := by
  unfold XDF1021_12 XDF1021_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_13 : Q.Le XDF1021_13 (LwS gDF1021 (UDF1021.drop 3251) (LDF1021.drop 3251) (ADF1021.drop 3251) 3251 250 XDF1021_12) := by
  unfold XDF1021_13 XDF1021_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_14 : Q.Le XDF1021_14 (LwS gDF1021 (UDF1021.drop 3501) (LDF1021.drop 3501) (ADF1021.drop 3501) 3501 250 XDF1021_13) := by
  unfold XDF1021_14 XDF1021_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_15 : Q.Le XDF1021_15 (LwS gDF1021 (UDF1021.drop 3751) (LDF1021.drop 3751) (ADF1021.drop 3751) 3751 250 XDF1021_14) := by
  unfold XDF1021_15 XDF1021_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_16 : Q.Le XDF1021_16 (LwS gDF1021 (UDF1021.drop 4001) (LDF1021.drop 4001) (ADF1021.drop 4001) 4001 250 XDF1021_15) := by
  unfold XDF1021_16 XDF1021_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_17 : Q.Le XDF1021_17 (LwS gDF1021 (UDF1021.drop 4251) (LDF1021.drop 4251) (ADF1021.drop 4251) 4251 250 XDF1021_16) := by
  unfold XDF1021_17 XDF1021_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_18 : Q.Le XDF1021_18 (LwS gDF1021 (UDF1021.drop 4501) (LDF1021.drop 4501) (ADF1021.drop 4501) 4501 250 XDF1021_17) := by
  unfold XDF1021_18 XDF1021_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_19 : Q.Le XDF1021_19 (LwS gDF1021 (UDF1021.drop 4751) (LDF1021.drop 4751) (ADF1021.drop 4751) 4751 250 XDF1021_18) := by
  unfold XDF1021_19 XDF1021_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_20 : Q.Le XDF1021_20 (LwS gDF1021 (UDF1021.drop 5001) (LDF1021.drop 5001) (ADF1021.drop 5001) 5001 250 XDF1021_19) := by
  unfold XDF1021_20 XDF1021_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_21 : Q.Le XDF1021_21 (LwS gDF1021 (UDF1021.drop 5251) (LDF1021.drop 5251) (ADF1021.drop 5251) 5251 250 XDF1021_20) := by
  unfold XDF1021_21 XDF1021_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_22 : Q.Le XDF1021_22 (LwS gDF1021 (UDF1021.drop 5501) (LDF1021.drop 5501) (ADF1021.drop 5501) 5501 250 XDF1021_21) := by
  unfold XDF1021_22 XDF1021_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_23 : Q.Le XDF1021_23 (LwS gDF1021 (UDF1021.drop 5751) (LDF1021.drop 5751) (ADF1021.drop 5751) 5751 85 XDF1021_22) := by
  unfold XDF1021_23 XDF1021_22; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
