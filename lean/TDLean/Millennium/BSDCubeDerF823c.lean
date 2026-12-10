/-
  TDLean.Millennium.BSDCubeDerF823c -- kernel checks `lwFDF823_6` … `lwFDF823_20` of `BSDCubeDerF823` (generated; see `BSDCubeDerF823`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF823a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF823_6 : Q.Le XDF823_6 (LwS gDF823 (UDF823.drop 1501) (LDF823.drop 1501) (ADF823.drop 1501) 1501 250 XDF823_5) := by
  unfold XDF823_6 XDF823_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_7 : Q.Le XDF823_7 (LwS gDF823 (UDF823.drop 1751) (LDF823.drop 1751) (ADF823.drop 1751) 1751 250 XDF823_6) := by
  unfold XDF823_7 XDF823_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_8 : Q.Le XDF823_8 (LwS gDF823 (UDF823.drop 2001) (LDF823.drop 2001) (ADF823.drop 2001) 2001 250 XDF823_7) := by
  unfold XDF823_8 XDF823_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_9 : Q.Le XDF823_9 (LwS gDF823 (UDF823.drop 2251) (LDF823.drop 2251) (ADF823.drop 2251) 2251 250 XDF823_8) := by
  unfold XDF823_9 XDF823_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_10 : Q.Le XDF823_10 (LwS gDF823 (UDF823.drop 2501) (LDF823.drop 2501) (ADF823.drop 2501) 2501 250 XDF823_9) := by
  unfold XDF823_10 XDF823_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_11 : Q.Le XDF823_11 (LwS gDF823 (UDF823.drop 2751) (LDF823.drop 2751) (ADF823.drop 2751) 2751 250 XDF823_10) := by
  unfold XDF823_11 XDF823_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_12 : Q.Le XDF823_12 (LwS gDF823 (UDF823.drop 3001) (LDF823.drop 3001) (ADF823.drop 3001) 3001 250 XDF823_11) := by
  unfold XDF823_12 XDF823_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_13 : Q.Le XDF823_13 (LwS gDF823 (UDF823.drop 3251) (LDF823.drop 3251) (ADF823.drop 3251) 3251 250 XDF823_12) := by
  unfold XDF823_13 XDF823_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_14 : Q.Le XDF823_14 (LwS gDF823 (UDF823.drop 3501) (LDF823.drop 3501) (ADF823.drop 3501) 3501 250 XDF823_13) := by
  unfold XDF823_14 XDF823_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_15 : Q.Le XDF823_15 (LwS gDF823 (UDF823.drop 3751) (LDF823.drop 3751) (ADF823.drop 3751) 3751 250 XDF823_14) := by
  unfold XDF823_15 XDF823_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_16 : Q.Le XDF823_16 (LwS gDF823 (UDF823.drop 4001) (LDF823.drop 4001) (ADF823.drop 4001) 4001 250 XDF823_15) := by
  unfold XDF823_16 XDF823_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_17 : Q.Le XDF823_17 (LwS gDF823 (UDF823.drop 4251) (LDF823.drop 4251) (ADF823.drop 4251) 4251 250 XDF823_16) := by
  unfold XDF823_17 XDF823_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_18 : Q.Le XDF823_18 (LwS gDF823 (UDF823.drop 4501) (LDF823.drop 4501) (ADF823.drop 4501) 4501 250 XDF823_17) := by
  unfold XDF823_18 XDF823_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_19 : Q.Le XDF823_19 (LwS gDF823 (UDF823.drop 4751) (LDF823.drop 4751) (ADF823.drop 4751) 4751 250 XDF823_18) := by
  unfold XDF823_19 XDF823_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_20 : Q.Le XDF823_20 (LwS gDF823 (UDF823.drop 5001) (LDF823.drop 5001) (ADF823.drop 5001) 5001 131 XDF823_19) := by
  unfold XDF823_20 XDF823_19; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
