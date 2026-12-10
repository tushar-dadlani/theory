/-
  TDLean.Millennium.BSDCubeDerF683c -- kernel checks `lwFDF683_6` … `lwFDF683_17` of `BSDCubeDerF683` (generated; see `BSDCubeDerF683`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF683a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF683_6 : Q.Le XDF683_6 (LwS gDF683 (UDF683.drop 1501) (LDF683.drop 1501) (ADF683.drop 1501) 1501 250 XDF683_5) := by
  unfold XDF683_6 XDF683_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_7 : Q.Le XDF683_7 (LwS gDF683 (UDF683.drop 1751) (LDF683.drop 1751) (ADF683.drop 1751) 1751 250 XDF683_6) := by
  unfold XDF683_7 XDF683_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_8 : Q.Le XDF683_8 (LwS gDF683 (UDF683.drop 2001) (LDF683.drop 2001) (ADF683.drop 2001) 2001 250 XDF683_7) := by
  unfold XDF683_8 XDF683_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_9 : Q.Le XDF683_9 (LwS gDF683 (UDF683.drop 2251) (LDF683.drop 2251) (ADF683.drop 2251) 2251 250 XDF683_8) := by
  unfold XDF683_9 XDF683_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_10 : Q.Le XDF683_10 (LwS gDF683 (UDF683.drop 2501) (LDF683.drop 2501) (ADF683.drop 2501) 2501 250 XDF683_9) := by
  unfold XDF683_10 XDF683_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_11 : Q.Le XDF683_11 (LwS gDF683 (UDF683.drop 2751) (LDF683.drop 2751) (ADF683.drop 2751) 2751 250 XDF683_10) := by
  unfold XDF683_11 XDF683_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_12 : Q.Le XDF683_12 (LwS gDF683 (UDF683.drop 3001) (LDF683.drop 3001) (ADF683.drop 3001) 3001 250 XDF683_11) := by
  unfold XDF683_12 XDF683_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_13 : Q.Le XDF683_13 (LwS gDF683 (UDF683.drop 3251) (LDF683.drop 3251) (ADF683.drop 3251) 3251 250 XDF683_12) := by
  unfold XDF683_13 XDF683_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_14 : Q.Le XDF683_14 (LwS gDF683 (UDF683.drop 3501) (LDF683.drop 3501) (ADF683.drop 3501) 3501 250 XDF683_13) := by
  unfold XDF683_14 XDF683_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_15 : Q.Le XDF683_15 (LwS gDF683 (UDF683.drop 3751) (LDF683.drop 3751) (ADF683.drop 3751) 3751 250 XDF683_14) := by
  unfold XDF683_15 XDF683_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_16 : Q.Le XDF683_16 (LwS gDF683 (UDF683.drop 4001) (LDF683.drop 4001) (ADF683.drop 4001) 4001 250 XDF683_15) := by
  unfold XDF683_16 XDF683_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_17 : Q.Le XDF683_17 (LwS gDF683 (UDF683.drop 4251) (LDF683.drop 4251) (ADF683.drop 4251) 4251 8 XDF683_16) := by
  unfold XDF683_17 XDF683_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
