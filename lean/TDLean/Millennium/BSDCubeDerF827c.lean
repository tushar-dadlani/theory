/-
  TDLean.Millennium.BSDCubeDerF827c -- kernel checks `lwFDF827_6` … `lwFDF827_18` of `BSDCubeDerF827` (generated; see `BSDCubeDerF827`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF827a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF827_6 : Q.Le XDF827_6 (LwS gDF827 (UDF827.drop 1501) (LDF827.drop 1501) (ADF827.drop 1501) 1501 250 XDF827_5) := by
  unfold XDF827_6 XDF827_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_7 : Q.Le XDF827_7 (LwS gDF827 (UDF827.drop 1751) (LDF827.drop 1751) (ADF827.drop 1751) 1751 250 XDF827_6) := by
  unfold XDF827_7 XDF827_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_8 : Q.Le XDF827_8 (LwS gDF827 (UDF827.drop 2001) (LDF827.drop 2001) (ADF827.drop 2001) 2001 250 XDF827_7) := by
  unfold XDF827_8 XDF827_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_9 : Q.Le XDF827_9 (LwS gDF827 (UDF827.drop 2251) (LDF827.drop 2251) (ADF827.drop 2251) 2251 250 XDF827_8) := by
  unfold XDF827_9 XDF827_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_10 : Q.Le XDF827_10 (LwS gDF827 (UDF827.drop 2501) (LDF827.drop 2501) (ADF827.drop 2501) 2501 250 XDF827_9) := by
  unfold XDF827_10 XDF827_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_11 : Q.Le XDF827_11 (LwS gDF827 (UDF827.drop 2751) (LDF827.drop 2751) (ADF827.drop 2751) 2751 250 XDF827_10) := by
  unfold XDF827_11 XDF827_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_12 : Q.Le XDF827_12 (LwS gDF827 (UDF827.drop 3001) (LDF827.drop 3001) (ADF827.drop 3001) 3001 250 XDF827_11) := by
  unfold XDF827_12 XDF827_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_13 : Q.Le XDF827_13 (LwS gDF827 (UDF827.drop 3251) (LDF827.drop 3251) (ADF827.drop 3251) 3251 250 XDF827_12) := by
  unfold XDF827_13 XDF827_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_14 : Q.Le XDF827_14 (LwS gDF827 (UDF827.drop 3501) (LDF827.drop 3501) (ADF827.drop 3501) 3501 250 XDF827_13) := by
  unfold XDF827_14 XDF827_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_15 : Q.Le XDF827_15 (LwS gDF827 (UDF827.drop 3751) (LDF827.drop 3751) (ADF827.drop 3751) 3751 250 XDF827_14) := by
  unfold XDF827_15 XDF827_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_16 : Q.Le XDF827_16 (LwS gDF827 (UDF827.drop 4001) (LDF827.drop 4001) (ADF827.drop 4001) 4001 250 XDF827_15) := by
  unfold XDF827_16 XDF827_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_17 : Q.Le XDF827_17 (LwS gDF827 (UDF827.drop 4251) (LDF827.drop 4251) (ADF827.drop 4251) 4251 250 XDF827_16) := by
  unfold XDF827_17 XDF827_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF827_18 : Q.Le XDF827_18 (LwS gDF827 (UDF827.drop 4501) (LDF827.drop 4501) (ADF827.drop 4501) 4501 226 XDF827_17) := by
  unfold XDF827_18 XDF827_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
