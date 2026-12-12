/-
  TDLean.Millennium.BSDCubeDerF1439c -- kernel checks `lwFDF1439_2` … `lwFDF1439_14` of `BSDCubeDerF1439` (generated; see `BSDCubeDerF1439`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1439a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1439_2 : Q.Le XDF1439_2 (LwS gDF1439 (UDF1439.drop 501) (LDF1439.drop 501) (ADF1439.drop 501) 501 250 XDF1439_1) := by
  unfold XDF1439_2 XDF1439_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_3 : Q.Le XDF1439_3 (LwS gDF1439 (UDF1439.drop 751) (LDF1439.drop 751) (ADF1439.drop 751) 751 250 XDF1439_2) := by
  unfold XDF1439_3 XDF1439_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_4 : Q.Le XDF1439_4 (LwS gDF1439 (UDF1439.drop 1001) (LDF1439.drop 1001) (ADF1439.drop 1001) 1001 250 XDF1439_3) := by
  unfold XDF1439_4 XDF1439_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_5 : Q.Le XDF1439_5 (LwS gDF1439 (UDF1439.drop 1251) (LDF1439.drop 1251) (ADF1439.drop 1251) 1251 250 XDF1439_4) := by
  unfold XDF1439_5 XDF1439_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_6 : Q.Le XDF1439_6 (LwS gDF1439 (UDF1439.drop 1501) (LDF1439.drop 1501) (ADF1439.drop 1501) 1501 250 XDF1439_5) := by
  unfold XDF1439_6 XDF1439_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_7 : Q.Le XDF1439_7 (LwS gDF1439 (UDF1439.drop 1751) (LDF1439.drop 1751) (ADF1439.drop 1751) 1751 250 XDF1439_6) := by
  unfold XDF1439_7 XDF1439_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_8 : Q.Le XDF1439_8 (LwS gDF1439 (UDF1439.drop 2001) (LDF1439.drop 2001) (ADF1439.drop 2001) 2001 250 XDF1439_7) := by
  unfold XDF1439_8 XDF1439_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_9 : Q.Le XDF1439_9 (LwS gDF1439 (UDF1439.drop 2251) (LDF1439.drop 2251) (ADF1439.drop 2251) 2251 250 XDF1439_8) := by
  unfold XDF1439_9 XDF1439_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_10 : Q.Le XDF1439_10 (LwS gDF1439 (UDF1439.drop 2501) (LDF1439.drop 2501) (ADF1439.drop 2501) 2501 250 XDF1439_9) := by
  unfold XDF1439_10 XDF1439_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_11 : Q.Le XDF1439_11 (LwS gDF1439 (UDF1439.drop 2751) (LDF1439.drop 2751) (ADF1439.drop 2751) 2751 250 XDF1439_10) := by
  unfold XDF1439_11 XDF1439_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_12 : Q.Le XDF1439_12 (LwS gDF1439 (UDF1439.drop 3001) (LDF1439.drop 3001) (ADF1439.drop 3001) 3001 250 XDF1439_11) := by
  unfold XDF1439_12 XDF1439_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_13 : Q.Le XDF1439_13 (LwS gDF1439 (UDF1439.drop 3251) (LDF1439.drop 3251) (ADF1439.drop 3251) 3251 250 XDF1439_12) := by
  unfold XDF1439_13 XDF1439_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_14 : Q.Le XDF1439_14 (LwS gDF1439 (UDF1439.drop 3501) (LDF1439.drop 3501) (ADF1439.drop 3501) 3501 250 XDF1439_13) := by
  unfold XDF1439_14 XDF1439_13; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
