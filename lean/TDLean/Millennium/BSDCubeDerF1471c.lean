/-
  TDLean.Millennium.BSDCubeDerF1471c -- kernel checks `lwFDF1471_3` … `lwFDF1471_17` of `BSDCubeDerF1471` (generated; see `BSDCubeDerF1471`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1471a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1471_3 : Q.Le XDF1471_3 (LwS gDF1471 (UDF1471.drop 751) (LDF1471.drop 751) (ADF1471.drop 751) 751 250 XDF1471_2) := by
  unfold XDF1471_3 XDF1471_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_4 : Q.Le XDF1471_4 (LwS gDF1471 (UDF1471.drop 1001) (LDF1471.drop 1001) (ADF1471.drop 1001) 1001 250 XDF1471_3) := by
  unfold XDF1471_4 XDF1471_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_5 : Q.Le XDF1471_5 (LwS gDF1471 (UDF1471.drop 1251) (LDF1471.drop 1251) (ADF1471.drop 1251) 1251 250 XDF1471_4) := by
  unfold XDF1471_5 XDF1471_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_6 : Q.Le XDF1471_6 (LwS gDF1471 (UDF1471.drop 1501) (LDF1471.drop 1501) (ADF1471.drop 1501) 1501 250 XDF1471_5) := by
  unfold XDF1471_6 XDF1471_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_7 : Q.Le XDF1471_7 (LwS gDF1471 (UDF1471.drop 1751) (LDF1471.drop 1751) (ADF1471.drop 1751) 1751 250 XDF1471_6) := by
  unfold XDF1471_7 XDF1471_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_8 : Q.Le XDF1471_8 (LwS gDF1471 (UDF1471.drop 2001) (LDF1471.drop 2001) (ADF1471.drop 2001) 2001 250 XDF1471_7) := by
  unfold XDF1471_8 XDF1471_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_9 : Q.Le XDF1471_9 (LwS gDF1471 (UDF1471.drop 2251) (LDF1471.drop 2251) (ADF1471.drop 2251) 2251 250 XDF1471_8) := by
  unfold XDF1471_9 XDF1471_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_10 : Q.Le XDF1471_10 (LwS gDF1471 (UDF1471.drop 2501) (LDF1471.drop 2501) (ADF1471.drop 2501) 2501 250 XDF1471_9) := by
  unfold XDF1471_10 XDF1471_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_11 : Q.Le XDF1471_11 (LwS gDF1471 (UDF1471.drop 2751) (LDF1471.drop 2751) (ADF1471.drop 2751) 2751 250 XDF1471_10) := by
  unfold XDF1471_11 XDF1471_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_12 : Q.Le XDF1471_12 (LwS gDF1471 (UDF1471.drop 3001) (LDF1471.drop 3001) (ADF1471.drop 3001) 3001 250 XDF1471_11) := by
  unfold XDF1471_12 XDF1471_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_13 : Q.Le XDF1471_13 (LwS gDF1471 (UDF1471.drop 3251) (LDF1471.drop 3251) (ADF1471.drop 3251) 3251 250 XDF1471_12) := by
  unfold XDF1471_13 XDF1471_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_14 : Q.Le XDF1471_14 (LwS gDF1471 (UDF1471.drop 3501) (LDF1471.drop 3501) (ADF1471.drop 3501) 3501 250 XDF1471_13) := by
  unfold XDF1471_14 XDF1471_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_15 : Q.Le XDF1471_15 (LwS gDF1471 (UDF1471.drop 3751) (LDF1471.drop 3751) (ADF1471.drop 3751) 3751 250 XDF1471_14) := by
  unfold XDF1471_15 XDF1471_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_16 : Q.Le XDF1471_16 (LwS gDF1471 (UDF1471.drop 4001) (LDF1471.drop 4001) (ADF1471.drop 4001) 4001 250 XDF1471_15) := by
  unfold XDF1471_16 XDF1471_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_17 : Q.Le XDF1471_17 (LwS gDF1471 (UDF1471.drop 4251) (LDF1471.drop 4251) (ADF1471.drop 4251) 4251 250 XDF1471_16) := by
  unfold XDF1471_17 XDF1471_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
