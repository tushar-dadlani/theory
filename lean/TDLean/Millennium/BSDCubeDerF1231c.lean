/-
  TDLean.Millennium.BSDCubeDerF1231c -- kernel checks `lwFDF1231_4` … `lwFDF1231_14` of `BSDCubeDerF1231` (generated; see `BSDCubeDerF1231`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1231a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1231_4 : Q.Le XDF1231_4 (LwS gDF1231 (UDF1231.drop 1001) (LDF1231.drop 1001) (ADF1231.drop 1001) 1001 250 XDF1231_3) := by
  unfold XDF1231_4 XDF1231_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_5 : Q.Le XDF1231_5 (LwS gDF1231 (UDF1231.drop 1251) (LDF1231.drop 1251) (ADF1231.drop 1251) 1251 250 XDF1231_4) := by
  unfold XDF1231_5 XDF1231_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_6 : Q.Le XDF1231_6 (LwS gDF1231 (UDF1231.drop 1501) (LDF1231.drop 1501) (ADF1231.drop 1501) 1501 250 XDF1231_5) := by
  unfold XDF1231_6 XDF1231_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_7 : Q.Le XDF1231_7 (LwS gDF1231 (UDF1231.drop 1751) (LDF1231.drop 1751) (ADF1231.drop 1751) 1751 250 XDF1231_6) := by
  unfold XDF1231_7 XDF1231_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_8 : Q.Le XDF1231_8 (LwS gDF1231 (UDF1231.drop 2001) (LDF1231.drop 2001) (ADF1231.drop 2001) 2001 250 XDF1231_7) := by
  unfold XDF1231_8 XDF1231_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_9 : Q.Le XDF1231_9 (LwS gDF1231 (UDF1231.drop 2251) (LDF1231.drop 2251) (ADF1231.drop 2251) 2251 250 XDF1231_8) := by
  unfold XDF1231_9 XDF1231_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_10 : Q.Le XDF1231_10 (LwS gDF1231 (UDF1231.drop 2501) (LDF1231.drop 2501) (ADF1231.drop 2501) 2501 250 XDF1231_9) := by
  unfold XDF1231_10 XDF1231_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_11 : Q.Le XDF1231_11 (LwS gDF1231 (UDF1231.drop 2751) (LDF1231.drop 2751) (ADF1231.drop 2751) 2751 250 XDF1231_10) := by
  unfold XDF1231_11 XDF1231_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_12 : Q.Le XDF1231_12 (LwS gDF1231 (UDF1231.drop 3001) (LDF1231.drop 3001) (ADF1231.drop 3001) 3001 250 XDF1231_11) := by
  unfold XDF1231_12 XDF1231_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_13 : Q.Le XDF1231_13 (LwS gDF1231 (UDF1231.drop 3251) (LDF1231.drop 3251) (ADF1231.drop 3251) 3251 250 XDF1231_12) := by
  unfold XDF1231_13 XDF1231_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_14 : Q.Le XDF1231_14 (LwS gDF1231 (UDF1231.drop 3501) (LDF1231.drop 3501) (ADF1231.drop 3501) 3501 192 XDF1231_13) := by
  unfold XDF1231_14 XDF1231_13; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
