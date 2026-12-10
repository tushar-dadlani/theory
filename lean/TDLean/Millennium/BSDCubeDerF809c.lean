/-
  TDLean.Millennium.BSDCubeDerF809c -- kernel checks `lwFDF809_5` … `lwFDF809_16` of `BSDCubeDerF809` (generated; see `BSDCubeDerF809`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF809a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF809_5 : Q.Le XDF809_5 (LwS gDF809 (UDF809.drop 1251) (LDF809.drop 1251) (ADF809.drop 1251) 1251 250 XDF809_4) := by
  unfold XDF809_5 XDF809_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_6 : Q.Le XDF809_6 (LwS gDF809 (UDF809.drop 1501) (LDF809.drop 1501) (ADF809.drop 1501) 1501 250 XDF809_5) := by
  unfold XDF809_6 XDF809_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_7 : Q.Le XDF809_7 (LwS gDF809 (UDF809.drop 1751) (LDF809.drop 1751) (ADF809.drop 1751) 1751 250 XDF809_6) := by
  unfold XDF809_7 XDF809_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_8 : Q.Le XDF809_8 (LwS gDF809 (UDF809.drop 2001) (LDF809.drop 2001) (ADF809.drop 2001) 2001 250 XDF809_7) := by
  unfold XDF809_8 XDF809_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_9 : Q.Le XDF809_9 (LwS gDF809 (UDF809.drop 2251) (LDF809.drop 2251) (ADF809.drop 2251) 2251 250 XDF809_8) := by
  unfold XDF809_9 XDF809_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_10 : Q.Le XDF809_10 (LwS gDF809 (UDF809.drop 2501) (LDF809.drop 2501) (ADF809.drop 2501) 2501 250 XDF809_9) := by
  unfold XDF809_10 XDF809_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_11 : Q.Le XDF809_11 (LwS gDF809 (UDF809.drop 2751) (LDF809.drop 2751) (ADF809.drop 2751) 2751 250 XDF809_10) := by
  unfold XDF809_11 XDF809_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_12 : Q.Le XDF809_12 (LwS gDF809 (UDF809.drop 3001) (LDF809.drop 3001) (ADF809.drop 3001) 3001 250 XDF809_11) := by
  unfold XDF809_12 XDF809_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_13 : Q.Le XDF809_13 (LwS gDF809 (UDF809.drop 3251) (LDF809.drop 3251) (ADF809.drop 3251) 3251 250 XDF809_12) := by
  unfold XDF809_13 XDF809_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_14 : Q.Le XDF809_14 (LwS gDF809 (UDF809.drop 3501) (LDF809.drop 3501) (ADF809.drop 3501) 3501 250 XDF809_13) := by
  unfold XDF809_14 XDF809_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_15 : Q.Le XDF809_15 (LwS gDF809 (UDF809.drop 3751) (LDF809.drop 3751) (ADF809.drop 3751) 3751 250 XDF809_14) := by
  unfold XDF809_15 XDF809_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_16 : Q.Le XDF809_16 (LwS gDF809 (UDF809.drop 4001) (LDF809.drop 4001) (ADF809.drop 4001) 4001 203 XDF809_15) := by
  unfold XDF809_16 XDF809_15; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
