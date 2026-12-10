/-
  TDLean.Millennium.BSDCubeDerF769c -- kernel checks `lwFDF769_5` … `lwFDF769_15` of `BSDCubeDerF769` (generated; see `BSDCubeDerF769`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF769a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF769_5 : Q.Le XDF769_5 (LwS gDF769 (UDF769.drop 1251) (LDF769.drop 1251) (ADF769.drop 1251) 1251 250 XDF769_4) := by
  unfold XDF769_5 XDF769_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_6 : Q.Le XDF769_6 (LwS gDF769 (UDF769.drop 1501) (LDF769.drop 1501) (ADF769.drop 1501) 1501 250 XDF769_5) := by
  unfold XDF769_6 XDF769_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_7 : Q.Le XDF769_7 (LwS gDF769 (UDF769.drop 1751) (LDF769.drop 1751) (ADF769.drop 1751) 1751 250 XDF769_6) := by
  unfold XDF769_7 XDF769_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_8 : Q.Le XDF769_8 (LwS gDF769 (UDF769.drop 2001) (LDF769.drop 2001) (ADF769.drop 2001) 2001 250 XDF769_7) := by
  unfold XDF769_8 XDF769_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_9 : Q.Le XDF769_9 (LwS gDF769 (UDF769.drop 2251) (LDF769.drop 2251) (ADF769.drop 2251) 2251 250 XDF769_8) := by
  unfold XDF769_9 XDF769_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_10 : Q.Le XDF769_10 (LwS gDF769 (UDF769.drop 2501) (LDF769.drop 2501) (ADF769.drop 2501) 2501 250 XDF769_9) := by
  unfold XDF769_10 XDF769_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_11 : Q.Le XDF769_11 (LwS gDF769 (UDF769.drop 2751) (LDF769.drop 2751) (ADF769.drop 2751) 2751 250 XDF769_10) := by
  unfold XDF769_11 XDF769_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_12 : Q.Le XDF769_12 (LwS gDF769 (UDF769.drop 3001) (LDF769.drop 3001) (ADF769.drop 3001) 3001 250 XDF769_11) := by
  unfold XDF769_12 XDF769_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_13 : Q.Le XDF769_13 (LwS gDF769 (UDF769.drop 3251) (LDF769.drop 3251) (ADF769.drop 3251) 3251 250 XDF769_12) := by
  unfold XDF769_13 XDF769_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_14 : Q.Le XDF769_14 (LwS gDF769 (UDF769.drop 3501) (LDF769.drop 3501) (ADF769.drop 3501) 3501 250 XDF769_13) := by
  unfold XDF769_14 XDF769_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_15 : Q.Le XDF769_15 (LwS gDF769 (UDF769.drop 3751) (LDF769.drop 3751) (ADF769.drop 3751) 3751 245 XDF769_14) := by
  unfold XDF769_15 XDF769_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
