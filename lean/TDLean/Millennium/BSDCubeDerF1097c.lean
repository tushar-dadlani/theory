/-
  TDLean.Millennium.BSDCubeDerF1097c -- kernel checks `lwFDF1097_8` … `lwFDF1097_25` of `BSDCubeDerF1097` (generated; see `BSDCubeDerF1097`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1097a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1097_8 : Q.Le XDF1097_8 (LwS gDF1097 (UDF1097.drop 2001) (LDF1097.drop 2001) (ADF1097.drop 2001) 2001 250 XDF1097_7) := by
  unfold XDF1097_8 XDF1097_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_9 : Q.Le XDF1097_9 (LwS gDF1097 (UDF1097.drop 2251) (LDF1097.drop 2251) (ADF1097.drop 2251) 2251 250 XDF1097_8) := by
  unfold XDF1097_9 XDF1097_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_10 : Q.Le XDF1097_10 (LwS gDF1097 (UDF1097.drop 2501) (LDF1097.drop 2501) (ADF1097.drop 2501) 2501 250 XDF1097_9) := by
  unfold XDF1097_10 XDF1097_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_11 : Q.Le XDF1097_11 (LwS gDF1097 (UDF1097.drop 2751) (LDF1097.drop 2751) (ADF1097.drop 2751) 2751 250 XDF1097_10) := by
  unfold XDF1097_11 XDF1097_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_12 : Q.Le XDF1097_12 (LwS gDF1097 (UDF1097.drop 3001) (LDF1097.drop 3001) (ADF1097.drop 3001) 3001 250 XDF1097_11) := by
  unfold XDF1097_12 XDF1097_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_13 : Q.Le XDF1097_13 (LwS gDF1097 (UDF1097.drop 3251) (LDF1097.drop 3251) (ADF1097.drop 3251) 3251 250 XDF1097_12) := by
  unfold XDF1097_13 XDF1097_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_14 : Q.Le XDF1097_14 (LwS gDF1097 (UDF1097.drop 3501) (LDF1097.drop 3501) (ADF1097.drop 3501) 3501 250 XDF1097_13) := by
  unfold XDF1097_14 XDF1097_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_15 : Q.Le XDF1097_15 (LwS gDF1097 (UDF1097.drop 3751) (LDF1097.drop 3751) (ADF1097.drop 3751) 3751 250 XDF1097_14) := by
  unfold XDF1097_15 XDF1097_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_16 : Q.Le XDF1097_16 (LwS gDF1097 (UDF1097.drop 4001) (LDF1097.drop 4001) (ADF1097.drop 4001) 4001 250 XDF1097_15) := by
  unfold XDF1097_16 XDF1097_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_17 : Q.Le XDF1097_17 (LwS gDF1097 (UDF1097.drop 4251) (LDF1097.drop 4251) (ADF1097.drop 4251) 4251 250 XDF1097_16) := by
  unfold XDF1097_17 XDF1097_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_18 : Q.Le XDF1097_18 (LwS gDF1097 (UDF1097.drop 4501) (LDF1097.drop 4501) (ADF1097.drop 4501) 4501 250 XDF1097_17) := by
  unfold XDF1097_18 XDF1097_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_19 : Q.Le XDF1097_19 (LwS gDF1097 (UDF1097.drop 4751) (LDF1097.drop 4751) (ADF1097.drop 4751) 4751 250 XDF1097_18) := by
  unfold XDF1097_19 XDF1097_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_20 : Q.Le XDF1097_20 (LwS gDF1097 (UDF1097.drop 5001) (LDF1097.drop 5001) (ADF1097.drop 5001) 5001 250 XDF1097_19) := by
  unfold XDF1097_20 XDF1097_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_21 : Q.Le XDF1097_21 (LwS gDF1097 (UDF1097.drop 5251) (LDF1097.drop 5251) (ADF1097.drop 5251) 5251 250 XDF1097_20) := by
  unfold XDF1097_21 XDF1097_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_22 : Q.Le XDF1097_22 (LwS gDF1097 (UDF1097.drop 5501) (LDF1097.drop 5501) (ADF1097.drop 5501) 5501 250 XDF1097_21) := by
  unfold XDF1097_22 XDF1097_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_23 : Q.Le XDF1097_23 (LwS gDF1097 (UDF1097.drop 5751) (LDF1097.drop 5751) (ADF1097.drop 5751) 5751 250 XDF1097_22) := by
  unfold XDF1097_23 XDF1097_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_24 : Q.Le XDF1097_24 (LwS gDF1097 (UDF1097.drop 6001) (LDF1097.drop 6001) (ADF1097.drop 6001) 6001 250 XDF1097_23) := by
  unfold XDF1097_24 XDF1097_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1097_25 : Q.Le XDF1097_25 (LwS gDF1097 (UDF1097.drop 6251) (LDF1097.drop 6251) (ADF1097.drop 6251) 6251 20 XDF1097_24) := by
  unfold XDF1097_25 XDF1097_24; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
