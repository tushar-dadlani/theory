/-
  TDLean.Millennium.BSDCubeDerF751c -- kernel checks `lwFDF751_6` … `lwFDF751_18` of `BSDCubeDerF751` (generated; see `BSDCubeDerF751`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF751a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF751_6 : Q.Le XDF751_6 (LwS gDF751 (UDF751.drop 1501) (LDF751.drop 1501) (ADF751.drop 1501) 1501 250 XDF751_5) := by
  unfold XDF751_6 XDF751_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_7 : Q.Le XDF751_7 (LwS gDF751 (UDF751.drop 1751) (LDF751.drop 1751) (ADF751.drop 1751) 1751 250 XDF751_6) := by
  unfold XDF751_7 XDF751_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_8 : Q.Le XDF751_8 (LwS gDF751 (UDF751.drop 2001) (LDF751.drop 2001) (ADF751.drop 2001) 2001 250 XDF751_7) := by
  unfold XDF751_8 XDF751_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_9 : Q.Le XDF751_9 (LwS gDF751 (UDF751.drop 2251) (LDF751.drop 2251) (ADF751.drop 2251) 2251 250 XDF751_8) := by
  unfold XDF751_9 XDF751_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_10 : Q.Le XDF751_10 (LwS gDF751 (UDF751.drop 2501) (LDF751.drop 2501) (ADF751.drop 2501) 2501 250 XDF751_9) := by
  unfold XDF751_10 XDF751_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_11 : Q.Le XDF751_11 (LwS gDF751 (UDF751.drop 2751) (LDF751.drop 2751) (ADF751.drop 2751) 2751 250 XDF751_10) := by
  unfold XDF751_11 XDF751_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_12 : Q.Le XDF751_12 (LwS gDF751 (UDF751.drop 3001) (LDF751.drop 3001) (ADF751.drop 3001) 3001 250 XDF751_11) := by
  unfold XDF751_12 XDF751_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_13 : Q.Le XDF751_13 (LwS gDF751 (UDF751.drop 3251) (LDF751.drop 3251) (ADF751.drop 3251) 3251 250 XDF751_12) := by
  unfold XDF751_13 XDF751_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_14 : Q.Le XDF751_14 (LwS gDF751 (UDF751.drop 3501) (LDF751.drop 3501) (ADF751.drop 3501) 3501 250 XDF751_13) := by
  unfold XDF751_14 XDF751_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_15 : Q.Le XDF751_15 (LwS gDF751 (UDF751.drop 3751) (LDF751.drop 3751) (ADF751.drop 3751) 3751 250 XDF751_14) := by
  unfold XDF751_15 XDF751_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_16 : Q.Le XDF751_16 (LwS gDF751 (UDF751.drop 4001) (LDF751.drop 4001) (ADF751.drop 4001) 4001 250 XDF751_15) := by
  unfold XDF751_16 XDF751_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_17 : Q.Le XDF751_17 (LwS gDF751 (UDF751.drop 4251) (LDF751.drop 4251) (ADF751.drop 4251) 4251 250 XDF751_16) := by
  unfold XDF751_17 XDF751_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF751_18 : Q.Le XDF751_18 (LwS gDF751 (UDF751.drop 4501) (LDF751.drop 4501) (ADF751.drop 4501) 4501 182 XDF751_17) := by
  unfold XDF751_18 XDF751_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
