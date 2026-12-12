/-
  TDLean.Millennium.BSDCubeDerF1483c -- kernel checks `lwFDF1483_5` … `lwFDF1483_17` of `BSDCubeDerF1483` (generated; see `BSDCubeDerF1483`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1483a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1483_5 : Q.Le XDF1483_5 (LwS gDF1483 (UDF1483.drop 1251) (LDF1483.drop 1251) (ADF1483.drop 1251) 1251 250 XDF1483_4) := by
  unfold XDF1483_5 XDF1483_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_6 : Q.Le XDF1483_6 (LwS gDF1483 (UDF1483.drop 1501) (LDF1483.drop 1501) (ADF1483.drop 1501) 1501 250 XDF1483_5) := by
  unfold XDF1483_6 XDF1483_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_7 : Q.Le XDF1483_7 (LwS gDF1483 (UDF1483.drop 1751) (LDF1483.drop 1751) (ADF1483.drop 1751) 1751 250 XDF1483_6) := by
  unfold XDF1483_7 XDF1483_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_8 : Q.Le XDF1483_8 (LwS gDF1483 (UDF1483.drop 2001) (LDF1483.drop 2001) (ADF1483.drop 2001) 2001 250 XDF1483_7) := by
  unfold XDF1483_8 XDF1483_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_9 : Q.Le XDF1483_9 (LwS gDF1483 (UDF1483.drop 2251) (LDF1483.drop 2251) (ADF1483.drop 2251) 2251 250 XDF1483_8) := by
  unfold XDF1483_9 XDF1483_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_10 : Q.Le XDF1483_10 (LwS gDF1483 (UDF1483.drop 2501) (LDF1483.drop 2501) (ADF1483.drop 2501) 2501 250 XDF1483_9) := by
  unfold XDF1483_10 XDF1483_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_11 : Q.Le XDF1483_11 (LwS gDF1483 (UDF1483.drop 2751) (LDF1483.drop 2751) (ADF1483.drop 2751) 2751 250 XDF1483_10) := by
  unfold XDF1483_11 XDF1483_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_12 : Q.Le XDF1483_12 (LwS gDF1483 (UDF1483.drop 3001) (LDF1483.drop 3001) (ADF1483.drop 3001) 3001 250 XDF1483_11) := by
  unfold XDF1483_12 XDF1483_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_13 : Q.Le XDF1483_13 (LwS gDF1483 (UDF1483.drop 3251) (LDF1483.drop 3251) (ADF1483.drop 3251) 3251 250 XDF1483_12) := by
  unfold XDF1483_13 XDF1483_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_14 : Q.Le XDF1483_14 (LwS gDF1483 (UDF1483.drop 3501) (LDF1483.drop 3501) (ADF1483.drop 3501) 3501 250 XDF1483_13) := by
  unfold XDF1483_14 XDF1483_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_15 : Q.Le XDF1483_15 (LwS gDF1483 (UDF1483.drop 3751) (LDF1483.drop 3751) (ADF1483.drop 3751) 3751 250 XDF1483_14) := by
  unfold XDF1483_15 XDF1483_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_16 : Q.Le XDF1483_16 (LwS gDF1483 (UDF1483.drop 4001) (LDF1483.drop 4001) (ADF1483.drop 4001) 4001 250 XDF1483_15) := by
  unfold XDF1483_16 XDF1483_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_17 : Q.Le XDF1483_17 (LwS gDF1483 (UDF1483.drop 4251) (LDF1483.drop 4251) (ADF1483.drop 4251) 4251 198 XDF1483_16) := by
  unfold XDF1483_17 XDF1483_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
