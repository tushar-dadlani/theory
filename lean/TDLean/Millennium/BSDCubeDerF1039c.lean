/-
  TDLean.Millennium.BSDCubeDerF1039c -- kernel checks `lwFDF1039_6` … `lwFDF1039_19` of `BSDCubeDerF1039` (generated; see `BSDCubeDerF1039`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1039a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1039_6 : Q.Le XDF1039_6 (LwS gDF1039 (UDF1039.drop 1501) (LDF1039.drop 1501) (ADF1039.drop 1501) 1501 250 XDF1039_5) := by
  unfold XDF1039_6 XDF1039_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_7 : Q.Le XDF1039_7 (LwS gDF1039 (UDF1039.drop 1751) (LDF1039.drop 1751) (ADF1039.drop 1751) 1751 250 XDF1039_6) := by
  unfold XDF1039_7 XDF1039_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_8 : Q.Le XDF1039_8 (LwS gDF1039 (UDF1039.drop 2001) (LDF1039.drop 2001) (ADF1039.drop 2001) 2001 250 XDF1039_7) := by
  unfold XDF1039_8 XDF1039_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_9 : Q.Le XDF1039_9 (LwS gDF1039 (UDF1039.drop 2251) (LDF1039.drop 2251) (ADF1039.drop 2251) 2251 250 XDF1039_8) := by
  unfold XDF1039_9 XDF1039_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_10 : Q.Le XDF1039_10 (LwS gDF1039 (UDF1039.drop 2501) (LDF1039.drop 2501) (ADF1039.drop 2501) 2501 250 XDF1039_9) := by
  unfold XDF1039_10 XDF1039_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_11 : Q.Le XDF1039_11 (LwS gDF1039 (UDF1039.drop 2751) (LDF1039.drop 2751) (ADF1039.drop 2751) 2751 250 XDF1039_10) := by
  unfold XDF1039_11 XDF1039_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_12 : Q.Le XDF1039_12 (LwS gDF1039 (UDF1039.drop 3001) (LDF1039.drop 3001) (ADF1039.drop 3001) 3001 250 XDF1039_11) := by
  unfold XDF1039_12 XDF1039_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_13 : Q.Le XDF1039_13 (LwS gDF1039 (UDF1039.drop 3251) (LDF1039.drop 3251) (ADF1039.drop 3251) 3251 250 XDF1039_12) := by
  unfold XDF1039_13 XDF1039_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_14 : Q.Le XDF1039_14 (LwS gDF1039 (UDF1039.drop 3501) (LDF1039.drop 3501) (ADF1039.drop 3501) 3501 250 XDF1039_13) := by
  unfold XDF1039_14 XDF1039_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_15 : Q.Le XDF1039_15 (LwS gDF1039 (UDF1039.drop 3751) (LDF1039.drop 3751) (ADF1039.drop 3751) 3751 250 XDF1039_14) := by
  unfold XDF1039_15 XDF1039_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_16 : Q.Le XDF1039_16 (LwS gDF1039 (UDF1039.drop 4001) (LDF1039.drop 4001) (ADF1039.drop 4001) 4001 250 XDF1039_15) := by
  unfold XDF1039_16 XDF1039_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_17 : Q.Le XDF1039_17 (LwS gDF1039 (UDF1039.drop 4251) (LDF1039.drop 4251) (ADF1039.drop 4251) 4251 250 XDF1039_16) := by
  unfold XDF1039_17 XDF1039_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_18 : Q.Le XDF1039_18 (LwS gDF1039 (UDF1039.drop 4501) (LDF1039.drop 4501) (ADF1039.drop 4501) 4501 250 XDF1039_17) := by
  unfold XDF1039_18 XDF1039_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1039_19 : Q.Le XDF1039_19 (LwS gDF1039 (UDF1039.drop 4751) (LDF1039.drop 4751) (ADF1039.drop 4751) 4751 108 XDF1039_18) := by
  unfold XDF1039_19 XDF1039_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
