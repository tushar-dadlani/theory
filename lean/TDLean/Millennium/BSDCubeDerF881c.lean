/-
  TDLean.Millennium.BSDCubeDerF881c -- kernel checks `lwFDF881_6` … `lwFDF881_18` of `BSDCubeDerF881` (generated; see `BSDCubeDerF881`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF881a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF881_6 : Q.Le XDF881_6 (LwS gDF881 (UDF881.drop 1501) (LDF881.drop 1501) (ADF881.drop 1501) 1501 250 XDF881_5) := by
  unfold XDF881_6 XDF881_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_7 : Q.Le XDF881_7 (LwS gDF881 (UDF881.drop 1751) (LDF881.drop 1751) (ADF881.drop 1751) 1751 250 XDF881_6) := by
  unfold XDF881_7 XDF881_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_8 : Q.Le XDF881_8 (LwS gDF881 (UDF881.drop 2001) (LDF881.drop 2001) (ADF881.drop 2001) 2001 250 XDF881_7) := by
  unfold XDF881_8 XDF881_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_9 : Q.Le XDF881_9 (LwS gDF881 (UDF881.drop 2251) (LDF881.drop 2251) (ADF881.drop 2251) 2251 250 XDF881_8) := by
  unfold XDF881_9 XDF881_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_10 : Q.Le XDF881_10 (LwS gDF881 (UDF881.drop 2501) (LDF881.drop 2501) (ADF881.drop 2501) 2501 250 XDF881_9) := by
  unfold XDF881_10 XDF881_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_11 : Q.Le XDF881_11 (LwS gDF881 (UDF881.drop 2751) (LDF881.drop 2751) (ADF881.drop 2751) 2751 250 XDF881_10) := by
  unfold XDF881_11 XDF881_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_12 : Q.Le XDF881_12 (LwS gDF881 (UDF881.drop 3001) (LDF881.drop 3001) (ADF881.drop 3001) 3001 250 XDF881_11) := by
  unfold XDF881_12 XDF881_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_13 : Q.Le XDF881_13 (LwS gDF881 (UDF881.drop 3251) (LDF881.drop 3251) (ADF881.drop 3251) 3251 250 XDF881_12) := by
  unfold XDF881_13 XDF881_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_14 : Q.Le XDF881_14 (LwS gDF881 (UDF881.drop 3501) (LDF881.drop 3501) (ADF881.drop 3501) 3501 250 XDF881_13) := by
  unfold XDF881_14 XDF881_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_15 : Q.Le XDF881_15 (LwS gDF881 (UDF881.drop 3751) (LDF881.drop 3751) (ADF881.drop 3751) 3751 250 XDF881_14) := by
  unfold XDF881_15 XDF881_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_16 : Q.Le XDF881_16 (LwS gDF881 (UDF881.drop 4001) (LDF881.drop 4001) (ADF881.drop 4001) 4001 250 XDF881_15) := by
  unfold XDF881_16 XDF881_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_17 : Q.Le XDF881_17 (LwS gDF881 (UDF881.drop 4251) (LDF881.drop 4251) (ADF881.drop 4251) 4251 250 XDF881_16) := by
  unfold XDF881_17 XDF881_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_18 : Q.Le XDF881_18 (LwS gDF881 (UDF881.drop 4501) (LDF881.drop 4501) (ADF881.drop 4501) 4501 77 XDF881_17) := by
  unfold XDF881_18 XDF881_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
