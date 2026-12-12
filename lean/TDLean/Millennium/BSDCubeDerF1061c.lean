/-
  TDLean.Millennium.BSDCubeDerF1061c -- kernel checks `lwFDF1061_6` … `lwFDF1061_19` of `BSDCubeDerF1061` (generated; see `BSDCubeDerF1061`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1061a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1061_6 : Q.Le XDF1061_6 (LwS gDF1061 (UDF1061.drop 1501) (LDF1061.drop 1501) (ADF1061.drop 1501) 1501 250 XDF1061_5) := by
  unfold XDF1061_6 XDF1061_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_7 : Q.Le XDF1061_7 (LwS gDF1061 (UDF1061.drop 1751) (LDF1061.drop 1751) (ADF1061.drop 1751) 1751 250 XDF1061_6) := by
  unfold XDF1061_7 XDF1061_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_8 : Q.Le XDF1061_8 (LwS gDF1061 (UDF1061.drop 2001) (LDF1061.drop 2001) (ADF1061.drop 2001) 2001 250 XDF1061_7) := by
  unfold XDF1061_8 XDF1061_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_9 : Q.Le XDF1061_9 (LwS gDF1061 (UDF1061.drop 2251) (LDF1061.drop 2251) (ADF1061.drop 2251) 2251 250 XDF1061_8) := by
  unfold XDF1061_9 XDF1061_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_10 : Q.Le XDF1061_10 (LwS gDF1061 (UDF1061.drop 2501) (LDF1061.drop 2501) (ADF1061.drop 2501) 2501 250 XDF1061_9) := by
  unfold XDF1061_10 XDF1061_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_11 : Q.Le XDF1061_11 (LwS gDF1061 (UDF1061.drop 2751) (LDF1061.drop 2751) (ADF1061.drop 2751) 2751 250 XDF1061_10) := by
  unfold XDF1061_11 XDF1061_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_12 : Q.Le XDF1061_12 (LwS gDF1061 (UDF1061.drop 3001) (LDF1061.drop 3001) (ADF1061.drop 3001) 3001 250 XDF1061_11) := by
  unfold XDF1061_12 XDF1061_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_13 : Q.Le XDF1061_13 (LwS gDF1061 (UDF1061.drop 3251) (LDF1061.drop 3251) (ADF1061.drop 3251) 3251 250 XDF1061_12) := by
  unfold XDF1061_13 XDF1061_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_14 : Q.Le XDF1061_14 (LwS gDF1061 (UDF1061.drop 3501) (LDF1061.drop 3501) (ADF1061.drop 3501) 3501 250 XDF1061_13) := by
  unfold XDF1061_14 XDF1061_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_15 : Q.Le XDF1061_15 (LwS gDF1061 (UDF1061.drop 3751) (LDF1061.drop 3751) (ADF1061.drop 3751) 3751 250 XDF1061_14) := by
  unfold XDF1061_15 XDF1061_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_16 : Q.Le XDF1061_16 (LwS gDF1061 (UDF1061.drop 4001) (LDF1061.drop 4001) (ADF1061.drop 4001) 4001 250 XDF1061_15) := by
  unfold XDF1061_16 XDF1061_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_17 : Q.Le XDF1061_17 (LwS gDF1061 (UDF1061.drop 4251) (LDF1061.drop 4251) (ADF1061.drop 4251) 4251 250 XDF1061_16) := by
  unfold XDF1061_17 XDF1061_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_18 : Q.Le XDF1061_18 (LwS gDF1061 (UDF1061.drop 4501) (LDF1061.drop 4501) (ADF1061.drop 4501) 4501 250 XDF1061_17) := by
  unfold XDF1061_18 XDF1061_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_19 : Q.Le XDF1061_19 (LwS gDF1061 (UDF1061.drop 4751) (LDF1061.drop 4751) (ADF1061.drop 4751) 4751 211 XDF1061_18) := by
  unfold XDF1061_19 XDF1061_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
