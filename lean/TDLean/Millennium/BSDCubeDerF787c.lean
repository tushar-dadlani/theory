/-
  TDLean.Millennium.BSDCubeDerF787c -- kernel checks `lwFDF787_5` … `lwFDF787_16` of `BSDCubeDerF787` (generated; see `BSDCubeDerF787`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF787a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF787_5 : Q.Le XDF787_5 (LwS gDF787 (UDF787.drop 1251) (LDF787.drop 1251) (ADF787.drop 1251) 1251 250 XDF787_4) := by
  unfold XDF787_5 XDF787_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_6 : Q.Le XDF787_6 (LwS gDF787 (UDF787.drop 1501) (LDF787.drop 1501) (ADF787.drop 1501) 1501 250 XDF787_5) := by
  unfold XDF787_6 XDF787_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_7 : Q.Le XDF787_7 (LwS gDF787 (UDF787.drop 1751) (LDF787.drop 1751) (ADF787.drop 1751) 1751 250 XDF787_6) := by
  unfold XDF787_7 XDF787_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_8 : Q.Le XDF787_8 (LwS gDF787 (UDF787.drop 2001) (LDF787.drop 2001) (ADF787.drop 2001) 2001 250 XDF787_7) := by
  unfold XDF787_8 XDF787_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_9 : Q.Le XDF787_9 (LwS gDF787 (UDF787.drop 2251) (LDF787.drop 2251) (ADF787.drop 2251) 2251 250 XDF787_8) := by
  unfold XDF787_9 XDF787_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_10 : Q.Le XDF787_10 (LwS gDF787 (UDF787.drop 2501) (LDF787.drop 2501) (ADF787.drop 2501) 2501 250 XDF787_9) := by
  unfold XDF787_10 XDF787_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_11 : Q.Le XDF787_11 (LwS gDF787 (UDF787.drop 2751) (LDF787.drop 2751) (ADF787.drop 2751) 2751 250 XDF787_10) := by
  unfold XDF787_11 XDF787_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_12 : Q.Le XDF787_12 (LwS gDF787 (UDF787.drop 3001) (LDF787.drop 3001) (ADF787.drop 3001) 3001 250 XDF787_11) := by
  unfold XDF787_12 XDF787_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_13 : Q.Le XDF787_13 (LwS gDF787 (UDF787.drop 3251) (LDF787.drop 3251) (ADF787.drop 3251) 3251 250 XDF787_12) := by
  unfold XDF787_13 XDF787_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_14 : Q.Le XDF787_14 (LwS gDF787 (UDF787.drop 3501) (LDF787.drop 3501) (ADF787.drop 3501) 3501 250 XDF787_13) := by
  unfold XDF787_14 XDF787_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_15 : Q.Le XDF787_15 (LwS gDF787 (UDF787.drop 3751) (LDF787.drop 3751) (ADF787.drop 3751) 3751 250 XDF787_14) := by
  unfold XDF787_15 XDF787_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF787_16 : Q.Le XDF787_16 (LwS gDF787 (UDF787.drop 4001) (LDF787.drop 4001) (ADF787.drop 4001) 4001 89 XDF787_15) := by
  unfold XDF787_16 XDF787_15; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
