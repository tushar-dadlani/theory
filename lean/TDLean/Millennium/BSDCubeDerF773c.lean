/-
  TDLean.Millennium.BSDCubeDerF773c -- kernel checks `lwFDF773_5` … `lwFDF773_16` of `BSDCubeDerF773` (generated; see `BSDCubeDerF773`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF773a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF773_5 : Q.Le XDF773_5 (LwS gDF773 (UDF773.drop 1251) (LDF773.drop 1251) (ADF773.drop 1251) 1251 250 XDF773_4) := by
  unfold XDF773_5 XDF773_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_6 : Q.Le XDF773_6 (LwS gDF773 (UDF773.drop 1501) (LDF773.drop 1501) (ADF773.drop 1501) 1501 250 XDF773_5) := by
  unfold XDF773_6 XDF773_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_7 : Q.Le XDF773_7 (LwS gDF773 (UDF773.drop 1751) (LDF773.drop 1751) (ADF773.drop 1751) 1751 250 XDF773_6) := by
  unfold XDF773_7 XDF773_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_8 : Q.Le XDF773_8 (LwS gDF773 (UDF773.drop 2001) (LDF773.drop 2001) (ADF773.drop 2001) 2001 250 XDF773_7) := by
  unfold XDF773_8 XDF773_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_9 : Q.Le XDF773_9 (LwS gDF773 (UDF773.drop 2251) (LDF773.drop 2251) (ADF773.drop 2251) 2251 250 XDF773_8) := by
  unfold XDF773_9 XDF773_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_10 : Q.Le XDF773_10 (LwS gDF773 (UDF773.drop 2501) (LDF773.drop 2501) (ADF773.drop 2501) 2501 250 XDF773_9) := by
  unfold XDF773_10 XDF773_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_11 : Q.Le XDF773_11 (LwS gDF773 (UDF773.drop 2751) (LDF773.drop 2751) (ADF773.drop 2751) 2751 250 XDF773_10) := by
  unfold XDF773_11 XDF773_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_12 : Q.Le XDF773_12 (LwS gDF773 (UDF773.drop 3001) (LDF773.drop 3001) (ADF773.drop 3001) 3001 250 XDF773_11) := by
  unfold XDF773_12 XDF773_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_13 : Q.Le XDF773_13 (LwS gDF773 (UDF773.drop 3251) (LDF773.drop 3251) (ADF773.drop 3251) 3251 250 XDF773_12) := by
  unfold XDF773_13 XDF773_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_14 : Q.Le XDF773_14 (LwS gDF773 (UDF773.drop 3501) (LDF773.drop 3501) (ADF773.drop 3501) 3501 250 XDF773_13) := by
  unfold XDF773_14 XDF773_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_15 : Q.Le XDF773_15 (LwS gDF773 (UDF773.drop 3751) (LDF773.drop 3751) (ADF773.drop 3751) 3751 250 XDF773_14) := by
  unfold XDF773_15 XDF773_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF773_16 : Q.Le XDF773_16 (LwS gDF773 (UDF773.drop 4001) (LDF773.drop 4001) (ADF773.drop 4001) 4001 16 XDF773_15) := by
  unfold XDF773_16 XDF773_15; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
