/-
  TDLean.Millennium.BSDCubeDerF1213c -- kernel checks `lwFDF1213_4` … `lwFDF1213_14` of `BSDCubeDerF1213` (generated; see `BSDCubeDerF1213`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1213a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1213_4 : Q.Le XDF1213_4 (LwS gDF1213 (UDF1213.drop 1001) (LDF1213.drop 1001) (ADF1213.drop 1001) 1001 250 XDF1213_3) := by
  unfold XDF1213_4 XDF1213_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_5 : Q.Le XDF1213_5 (LwS gDF1213 (UDF1213.drop 1251) (LDF1213.drop 1251) (ADF1213.drop 1251) 1251 250 XDF1213_4) := by
  unfold XDF1213_5 XDF1213_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_6 : Q.Le XDF1213_6 (LwS gDF1213 (UDF1213.drop 1501) (LDF1213.drop 1501) (ADF1213.drop 1501) 1501 250 XDF1213_5) := by
  unfold XDF1213_6 XDF1213_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_7 : Q.Le XDF1213_7 (LwS gDF1213 (UDF1213.drop 1751) (LDF1213.drop 1751) (ADF1213.drop 1751) 1751 250 XDF1213_6) := by
  unfold XDF1213_7 XDF1213_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_8 : Q.Le XDF1213_8 (LwS gDF1213 (UDF1213.drop 2001) (LDF1213.drop 2001) (ADF1213.drop 2001) 2001 250 XDF1213_7) := by
  unfold XDF1213_8 XDF1213_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_9 : Q.Le XDF1213_9 (LwS gDF1213 (UDF1213.drop 2251) (LDF1213.drop 2251) (ADF1213.drop 2251) 2251 250 XDF1213_8) := by
  unfold XDF1213_9 XDF1213_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_10 : Q.Le XDF1213_10 (LwS gDF1213 (UDF1213.drop 2501) (LDF1213.drop 2501) (ADF1213.drop 2501) 2501 250 XDF1213_9) := by
  unfold XDF1213_10 XDF1213_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_11 : Q.Le XDF1213_11 (LwS gDF1213 (UDF1213.drop 2751) (LDF1213.drop 2751) (ADF1213.drop 2751) 2751 250 XDF1213_10) := by
  unfold XDF1213_11 XDF1213_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_12 : Q.Le XDF1213_12 (LwS gDF1213 (UDF1213.drop 3001) (LDF1213.drop 3001) (ADF1213.drop 3001) 3001 250 XDF1213_11) := by
  unfold XDF1213_12 XDF1213_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_13 : Q.Le XDF1213_13 (LwS gDF1213 (UDF1213.drop 3251) (LDF1213.drop 3251) (ADF1213.drop 3251) 3251 250 XDF1213_12) := by
  unfold XDF1213_13 XDF1213_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_14 : Q.Le XDF1213_14 (LwS gDF1213 (UDF1213.drop 3501) (LDF1213.drop 3501) (ADF1213.drop 3501) 3501 138 XDF1213_13) := by
  unfold XDF1213_14 XDF1213_13; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
