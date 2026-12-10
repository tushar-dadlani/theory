/-
  TDLean.Millennium.BSDCubeDerF953c -- kernel checks `lwFDF953_7` … `lwFDF953_21` of `BSDCubeDerF953` (generated; see `BSDCubeDerF953`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF953a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF953_7 : Q.Le XDF953_7 (LwS gDF953 (UDF953.drop 1751) (LDF953.drop 1751) (ADF953.drop 1751) 1751 250 XDF953_6) := by
  unfold XDF953_7 XDF953_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_8 : Q.Le XDF953_8 (LwS gDF953 (UDF953.drop 2001) (LDF953.drop 2001) (ADF953.drop 2001) 2001 250 XDF953_7) := by
  unfold XDF953_8 XDF953_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_9 : Q.Le XDF953_9 (LwS gDF953 (UDF953.drop 2251) (LDF953.drop 2251) (ADF953.drop 2251) 2251 250 XDF953_8) := by
  unfold XDF953_9 XDF953_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_10 : Q.Le XDF953_10 (LwS gDF953 (UDF953.drop 2501) (LDF953.drop 2501) (ADF953.drop 2501) 2501 250 XDF953_9) := by
  unfold XDF953_10 XDF953_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_11 : Q.Le XDF953_11 (LwS gDF953 (UDF953.drop 2751) (LDF953.drop 2751) (ADF953.drop 2751) 2751 250 XDF953_10) := by
  unfold XDF953_11 XDF953_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_12 : Q.Le XDF953_12 (LwS gDF953 (UDF953.drop 3001) (LDF953.drop 3001) (ADF953.drop 3001) 3001 250 XDF953_11) := by
  unfold XDF953_12 XDF953_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_13 : Q.Le XDF953_13 (LwS gDF953 (UDF953.drop 3251) (LDF953.drop 3251) (ADF953.drop 3251) 3251 250 XDF953_12) := by
  unfold XDF953_13 XDF953_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_14 : Q.Le XDF953_14 (LwS gDF953 (UDF953.drop 3501) (LDF953.drop 3501) (ADF953.drop 3501) 3501 250 XDF953_13) := by
  unfold XDF953_14 XDF953_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_15 : Q.Le XDF953_15 (LwS gDF953 (UDF953.drop 3751) (LDF953.drop 3751) (ADF953.drop 3751) 3751 250 XDF953_14) := by
  unfold XDF953_15 XDF953_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_16 : Q.Le XDF953_16 (LwS gDF953 (UDF953.drop 4001) (LDF953.drop 4001) (ADF953.drop 4001) 4001 250 XDF953_15) := by
  unfold XDF953_16 XDF953_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_17 : Q.Le XDF953_17 (LwS gDF953 (UDF953.drop 4251) (LDF953.drop 4251) (ADF953.drop 4251) 4251 250 XDF953_16) := by
  unfold XDF953_17 XDF953_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_18 : Q.Le XDF953_18 (LwS gDF953 (UDF953.drop 4501) (LDF953.drop 4501) (ADF953.drop 4501) 4501 250 XDF953_17) := by
  unfold XDF953_18 XDF953_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_19 : Q.Le XDF953_19 (LwS gDF953 (UDF953.drop 4751) (LDF953.drop 4751) (ADF953.drop 4751) 4751 250 XDF953_18) := by
  unfold XDF953_19 XDF953_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_20 : Q.Le XDF953_20 (LwS gDF953 (UDF953.drop 5001) (LDF953.drop 5001) (ADF953.drop 5001) 5001 250 XDF953_19) := by
  unfold XDF953_20 XDF953_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF953_21 : Q.Le XDF953_21 (LwS gDF953 (UDF953.drop 5251) (LDF953.drop 5251) (ADF953.drop 5251) 5251 197 XDF953_20) := by
  unfold XDF953_21 XDF953_20; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
