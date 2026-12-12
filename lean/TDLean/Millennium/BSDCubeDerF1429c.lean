/-
  TDLean.Millennium.BSDCubeDerF1429c -- kernel checks `lwFDF1429_6` … `lwFDF1429_18` of `BSDCubeDerF1429` (generated; see `BSDCubeDerF1429`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1429a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1429_6 : Q.Le XDF1429_6 (LwS gDF1429 (UDF1429.drop 1501) (LDF1429.drop 1501) (ADF1429.drop 1501) 1501 250 XDF1429_5) := by
  unfold XDF1429_6 XDF1429_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_7 : Q.Le XDF1429_7 (LwS gDF1429 (UDF1429.drop 1751) (LDF1429.drop 1751) (ADF1429.drop 1751) 1751 250 XDF1429_6) := by
  unfold XDF1429_7 XDF1429_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_8 : Q.Le XDF1429_8 (LwS gDF1429 (UDF1429.drop 2001) (LDF1429.drop 2001) (ADF1429.drop 2001) 2001 250 XDF1429_7) := by
  unfold XDF1429_8 XDF1429_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_9 : Q.Le XDF1429_9 (LwS gDF1429 (UDF1429.drop 2251) (LDF1429.drop 2251) (ADF1429.drop 2251) 2251 250 XDF1429_8) := by
  unfold XDF1429_9 XDF1429_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_10 : Q.Le XDF1429_10 (LwS gDF1429 (UDF1429.drop 2501) (LDF1429.drop 2501) (ADF1429.drop 2501) 2501 250 XDF1429_9) := by
  unfold XDF1429_10 XDF1429_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_11 : Q.Le XDF1429_11 (LwS gDF1429 (UDF1429.drop 2751) (LDF1429.drop 2751) (ADF1429.drop 2751) 2751 250 XDF1429_10) := by
  unfold XDF1429_11 XDF1429_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_12 : Q.Le XDF1429_12 (LwS gDF1429 (UDF1429.drop 3001) (LDF1429.drop 3001) (ADF1429.drop 3001) 3001 250 XDF1429_11) := by
  unfold XDF1429_12 XDF1429_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_13 : Q.Le XDF1429_13 (LwS gDF1429 (UDF1429.drop 3251) (LDF1429.drop 3251) (ADF1429.drop 3251) 3251 250 XDF1429_12) := by
  unfold XDF1429_13 XDF1429_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_14 : Q.Le XDF1429_14 (LwS gDF1429 (UDF1429.drop 3501) (LDF1429.drop 3501) (ADF1429.drop 3501) 3501 250 XDF1429_13) := by
  unfold XDF1429_14 XDF1429_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_15 : Q.Le XDF1429_15 (LwS gDF1429 (UDF1429.drop 3751) (LDF1429.drop 3751) (ADF1429.drop 3751) 3751 250 XDF1429_14) := by
  unfold XDF1429_15 XDF1429_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_16 : Q.Le XDF1429_16 (LwS gDF1429 (UDF1429.drop 4001) (LDF1429.drop 4001) (ADF1429.drop 4001) 4001 250 XDF1429_15) := by
  unfold XDF1429_16 XDF1429_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_17 : Q.Le XDF1429_17 (LwS gDF1429 (UDF1429.drop 4251) (LDF1429.drop 4251) (ADF1429.drop 4251) 4251 250 XDF1429_16) := by
  unfold XDF1429_17 XDF1429_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_18 : Q.Le XDF1429_18 (LwS gDF1429 (UDF1429.drop 4501) (LDF1429.drop 4501) (ADF1429.drop 4501) 4501 215 XDF1429_17) := by
  unfold XDF1429_18 XDF1429_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
