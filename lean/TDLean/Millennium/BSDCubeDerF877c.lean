/-
  TDLean.Millennium.BSDCubeDerF877c -- kernel checks `lwFDF877_6` … `lwFDF877_20` of `BSDCubeDerF877` (generated; see `BSDCubeDerF877`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF877a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF877_6 : Q.Le XDF877_6 (LwS gDF877 (UDF877.drop 1501) (LDF877.drop 1501) (ADF877.drop 1501) 1501 250 XDF877_5) := by
  unfold XDF877_6 XDF877_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_7 : Q.Le XDF877_7 (LwS gDF877 (UDF877.drop 1751) (LDF877.drop 1751) (ADF877.drop 1751) 1751 250 XDF877_6) := by
  unfold XDF877_7 XDF877_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_8 : Q.Le XDF877_8 (LwS gDF877 (UDF877.drop 2001) (LDF877.drop 2001) (ADF877.drop 2001) 2001 250 XDF877_7) := by
  unfold XDF877_8 XDF877_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_9 : Q.Le XDF877_9 (LwS gDF877 (UDF877.drop 2251) (LDF877.drop 2251) (ADF877.drop 2251) 2251 250 XDF877_8) := by
  unfold XDF877_9 XDF877_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_10 : Q.Le XDF877_10 (LwS gDF877 (UDF877.drop 2501) (LDF877.drop 2501) (ADF877.drop 2501) 2501 250 XDF877_9) := by
  unfold XDF877_10 XDF877_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_11 : Q.Le XDF877_11 (LwS gDF877 (UDF877.drop 2751) (LDF877.drop 2751) (ADF877.drop 2751) 2751 250 XDF877_10) := by
  unfold XDF877_11 XDF877_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_12 : Q.Le XDF877_12 (LwS gDF877 (UDF877.drop 3001) (LDF877.drop 3001) (ADF877.drop 3001) 3001 250 XDF877_11) := by
  unfold XDF877_12 XDF877_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_13 : Q.Le XDF877_13 (LwS gDF877 (UDF877.drop 3251) (LDF877.drop 3251) (ADF877.drop 3251) 3251 250 XDF877_12) := by
  unfold XDF877_13 XDF877_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_14 : Q.Le XDF877_14 (LwS gDF877 (UDF877.drop 3501) (LDF877.drop 3501) (ADF877.drop 3501) 3501 250 XDF877_13) := by
  unfold XDF877_14 XDF877_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_15 : Q.Le XDF877_15 (LwS gDF877 (UDF877.drop 3751) (LDF877.drop 3751) (ADF877.drop 3751) 3751 250 XDF877_14) := by
  unfold XDF877_15 XDF877_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_16 : Q.Le XDF877_16 (LwS gDF877 (UDF877.drop 4001) (LDF877.drop 4001) (ADF877.drop 4001) 4001 250 XDF877_15) := by
  unfold XDF877_16 XDF877_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_17 : Q.Le XDF877_17 (LwS gDF877 (UDF877.drop 4251) (LDF877.drop 4251) (ADF877.drop 4251) 4251 250 XDF877_16) := by
  unfold XDF877_17 XDF877_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_18 : Q.Le XDF877_18 (LwS gDF877 (UDF877.drop 4501) (LDF877.drop 4501) (ADF877.drop 4501) 4501 250 XDF877_17) := by
  unfold XDF877_18 XDF877_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_19 : Q.Le XDF877_19 (LwS gDF877 (UDF877.drop 4751) (LDF877.drop 4751) (ADF877.drop 4751) 4751 250 XDF877_18) := by
  unfold XDF877_19 XDF877_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF877_20 : Q.Le XDF877_20 (LwS gDF877 (UDF877.drop 5001) (LDF877.drop 5001) (ADF877.drop 5001) 5001 12 XDF877_19) := by
  unfold XDF877_20 XDF877_19; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
