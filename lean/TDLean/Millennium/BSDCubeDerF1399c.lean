/-
  TDLean.Millennium.BSDCubeDerF1399c -- kernel checks `lwFDF1399_2` … `lwFDF1399_15` of `BSDCubeDerF1399` (generated; see `BSDCubeDerF1399`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1399a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1399_2 : Q.Le XDF1399_2 (LwS gDF1399 (UDF1399.drop 501) (LDF1399.drop 501) (ADF1399.drop 501) 501 250 XDF1399_1) := by
  unfold XDF1399_2 XDF1399_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_3 : Q.Le XDF1399_3 (LwS gDF1399 (UDF1399.drop 751) (LDF1399.drop 751) (ADF1399.drop 751) 751 250 XDF1399_2) := by
  unfold XDF1399_3 XDF1399_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_4 : Q.Le XDF1399_4 (LwS gDF1399 (UDF1399.drop 1001) (LDF1399.drop 1001) (ADF1399.drop 1001) 1001 250 XDF1399_3) := by
  unfold XDF1399_4 XDF1399_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_5 : Q.Le XDF1399_5 (LwS gDF1399 (UDF1399.drop 1251) (LDF1399.drop 1251) (ADF1399.drop 1251) 1251 250 XDF1399_4) := by
  unfold XDF1399_5 XDF1399_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_6 : Q.Le XDF1399_6 (LwS gDF1399 (UDF1399.drop 1501) (LDF1399.drop 1501) (ADF1399.drop 1501) 1501 250 XDF1399_5) := by
  unfold XDF1399_6 XDF1399_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_7 : Q.Le XDF1399_7 (LwS gDF1399 (UDF1399.drop 1751) (LDF1399.drop 1751) (ADF1399.drop 1751) 1751 250 XDF1399_6) := by
  unfold XDF1399_7 XDF1399_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_8 : Q.Le XDF1399_8 (LwS gDF1399 (UDF1399.drop 2001) (LDF1399.drop 2001) (ADF1399.drop 2001) 2001 250 XDF1399_7) := by
  unfold XDF1399_8 XDF1399_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_9 : Q.Le XDF1399_9 (LwS gDF1399 (UDF1399.drop 2251) (LDF1399.drop 2251) (ADF1399.drop 2251) 2251 250 XDF1399_8) := by
  unfold XDF1399_9 XDF1399_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_10 : Q.Le XDF1399_10 (LwS gDF1399 (UDF1399.drop 2501) (LDF1399.drop 2501) (ADF1399.drop 2501) 2501 250 XDF1399_9) := by
  unfold XDF1399_10 XDF1399_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_11 : Q.Le XDF1399_11 (LwS gDF1399 (UDF1399.drop 2751) (LDF1399.drop 2751) (ADF1399.drop 2751) 2751 250 XDF1399_10) := by
  unfold XDF1399_11 XDF1399_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_12 : Q.Le XDF1399_12 (LwS gDF1399 (UDF1399.drop 3001) (LDF1399.drop 3001) (ADF1399.drop 3001) 3001 250 XDF1399_11) := by
  unfold XDF1399_12 XDF1399_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_13 : Q.Le XDF1399_13 (LwS gDF1399 (UDF1399.drop 3251) (LDF1399.drop 3251) (ADF1399.drop 3251) 3251 250 XDF1399_12) := by
  unfold XDF1399_13 XDF1399_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_14 : Q.Le XDF1399_14 (LwS gDF1399 (UDF1399.drop 3501) (LDF1399.drop 3501) (ADF1399.drop 3501) 3501 250 XDF1399_13) := by
  unfold XDF1399_14 XDF1399_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_15 : Q.Le XDF1399_15 (LwS gDF1399 (UDF1399.drop 3751) (LDF1399.drop 3751) (ADF1399.drop 3751) 3751 250 XDF1399_14) := by
  unfold XDF1399_15 XDF1399_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
