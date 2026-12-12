/-
  TDLean.Millennium.BSDCubeDerF1453c -- kernel checks `lwFDF1453_2` … `lwFDF1453_15` of `BSDCubeDerF1453` (generated; see `BSDCubeDerF1453`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1453a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1453_2 : Q.Le XDF1453_2 (LwS gDF1453 (UDF1453.drop 501) (LDF1453.drop 501) (ADF1453.drop 501) 501 250 XDF1453_1) := by
  unfold XDF1453_2 XDF1453_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_3 : Q.Le XDF1453_3 (LwS gDF1453 (UDF1453.drop 751) (LDF1453.drop 751) (ADF1453.drop 751) 751 250 XDF1453_2) := by
  unfold XDF1453_3 XDF1453_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_4 : Q.Le XDF1453_4 (LwS gDF1453 (UDF1453.drop 1001) (LDF1453.drop 1001) (ADF1453.drop 1001) 1001 250 XDF1453_3) := by
  unfold XDF1453_4 XDF1453_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_5 : Q.Le XDF1453_5 (LwS gDF1453 (UDF1453.drop 1251) (LDF1453.drop 1251) (ADF1453.drop 1251) 1251 250 XDF1453_4) := by
  unfold XDF1453_5 XDF1453_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_6 : Q.Le XDF1453_6 (LwS gDF1453 (UDF1453.drop 1501) (LDF1453.drop 1501) (ADF1453.drop 1501) 1501 250 XDF1453_5) := by
  unfold XDF1453_6 XDF1453_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_7 : Q.Le XDF1453_7 (LwS gDF1453 (UDF1453.drop 1751) (LDF1453.drop 1751) (ADF1453.drop 1751) 1751 250 XDF1453_6) := by
  unfold XDF1453_7 XDF1453_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_8 : Q.Le XDF1453_8 (LwS gDF1453 (UDF1453.drop 2001) (LDF1453.drop 2001) (ADF1453.drop 2001) 2001 250 XDF1453_7) := by
  unfold XDF1453_8 XDF1453_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_9 : Q.Le XDF1453_9 (LwS gDF1453 (UDF1453.drop 2251) (LDF1453.drop 2251) (ADF1453.drop 2251) 2251 250 XDF1453_8) := by
  unfold XDF1453_9 XDF1453_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_10 : Q.Le XDF1453_10 (LwS gDF1453 (UDF1453.drop 2501) (LDF1453.drop 2501) (ADF1453.drop 2501) 2501 250 XDF1453_9) := by
  unfold XDF1453_10 XDF1453_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_11 : Q.Le XDF1453_11 (LwS gDF1453 (UDF1453.drop 2751) (LDF1453.drop 2751) (ADF1453.drop 2751) 2751 250 XDF1453_10) := by
  unfold XDF1453_11 XDF1453_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_12 : Q.Le XDF1453_12 (LwS gDF1453 (UDF1453.drop 3001) (LDF1453.drop 3001) (ADF1453.drop 3001) 3001 250 XDF1453_11) := by
  unfold XDF1453_12 XDF1453_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_13 : Q.Le XDF1453_13 (LwS gDF1453 (UDF1453.drop 3251) (LDF1453.drop 3251) (ADF1453.drop 3251) 3251 250 XDF1453_12) := by
  unfold XDF1453_13 XDF1453_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_14 : Q.Le XDF1453_14 (LwS gDF1453 (UDF1453.drop 3501) (LDF1453.drop 3501) (ADF1453.drop 3501) 3501 250 XDF1453_13) := by
  unfold XDF1453_14 XDF1453_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_15 : Q.Le XDF1453_15 (LwS gDF1453 (UDF1453.drop 3751) (LDF1453.drop 3751) (ADF1453.drop 3751) 3751 250 XDF1453_14) := by
  unfold XDF1453_15 XDF1453_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
