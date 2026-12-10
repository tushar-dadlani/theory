/-
  TDLean.Millennium.BSDCubeDerF701c -- kernel checks `lwFDF701_4` … `lwFDF701_14` of `BSDCubeDerF701` (generated; see `BSDCubeDerF701`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF701a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF701_4 : Q.Le XDF701_4 (LwS gDF701 (UDF701.drop 1001) (LDF701.drop 1001) (ADF701.drop 1001) 1001 250 XDF701_3) := by
  unfold XDF701_4 XDF701_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_5 : Q.Le XDF701_5 (LwS gDF701 (UDF701.drop 1251) (LDF701.drop 1251) (ADF701.drop 1251) 1251 250 XDF701_4) := by
  unfold XDF701_5 XDF701_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_6 : Q.Le XDF701_6 (LwS gDF701 (UDF701.drop 1501) (LDF701.drop 1501) (ADF701.drop 1501) 1501 250 XDF701_5) := by
  unfold XDF701_6 XDF701_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_7 : Q.Le XDF701_7 (LwS gDF701 (UDF701.drop 1751) (LDF701.drop 1751) (ADF701.drop 1751) 1751 250 XDF701_6) := by
  unfold XDF701_7 XDF701_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_8 : Q.Le XDF701_8 (LwS gDF701 (UDF701.drop 2001) (LDF701.drop 2001) (ADF701.drop 2001) 2001 250 XDF701_7) := by
  unfold XDF701_8 XDF701_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_9 : Q.Le XDF701_9 (LwS gDF701 (UDF701.drop 2251) (LDF701.drop 2251) (ADF701.drop 2251) 2251 250 XDF701_8) := by
  unfold XDF701_9 XDF701_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_10 : Q.Le XDF701_10 (LwS gDF701 (UDF701.drop 2501) (LDF701.drop 2501) (ADF701.drop 2501) 2501 250 XDF701_9) := by
  unfold XDF701_10 XDF701_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_11 : Q.Le XDF701_11 (LwS gDF701 (UDF701.drop 2751) (LDF701.drop 2751) (ADF701.drop 2751) 2751 250 XDF701_10) := by
  unfold XDF701_11 XDF701_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_12 : Q.Le XDF701_12 (LwS gDF701 (UDF701.drop 3001) (LDF701.drop 3001) (ADF701.drop 3001) 3001 250 XDF701_11) := by
  unfold XDF701_12 XDF701_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_13 : Q.Le XDF701_13 (LwS gDF701 (UDF701.drop 3251) (LDF701.drop 3251) (ADF701.drop 3251) 3251 250 XDF701_12) := by
  unfold XDF701_13 XDF701_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_14 : Q.Le XDF701_14 (LwS gDF701 (UDF701.drop 3501) (LDF701.drop 3501) (ADF701.drop 3501) 3501 142 XDF701_13) := by
  unfold XDF701_14 XDF701_13; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
