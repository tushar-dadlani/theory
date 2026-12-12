/-
  TDLean.Millennium.BSDCubeDerF1321c -- kernel checks `lwFDF1321_5` … `lwFDF1321_15` of `BSDCubeDerF1321` (generated; see `BSDCubeDerF1321`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1321a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1321_5 : Q.Le XDF1321_5 (LwS gDF1321 (UDF1321.drop 1251) (LDF1321.drop 1251) (ADF1321.drop 1251) 1251 250 XDF1321_4) := by
  unfold XDF1321_5 XDF1321_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_6 : Q.Le XDF1321_6 (LwS gDF1321 (UDF1321.drop 1501) (LDF1321.drop 1501) (ADF1321.drop 1501) 1501 250 XDF1321_5) := by
  unfold XDF1321_6 XDF1321_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_7 : Q.Le XDF1321_7 (LwS gDF1321 (UDF1321.drop 1751) (LDF1321.drop 1751) (ADF1321.drop 1751) 1751 250 XDF1321_6) := by
  unfold XDF1321_7 XDF1321_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_8 : Q.Le XDF1321_8 (LwS gDF1321 (UDF1321.drop 2001) (LDF1321.drop 2001) (ADF1321.drop 2001) 2001 250 XDF1321_7) := by
  unfold XDF1321_8 XDF1321_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_9 : Q.Le XDF1321_9 (LwS gDF1321 (UDF1321.drop 2251) (LDF1321.drop 2251) (ADF1321.drop 2251) 2251 250 XDF1321_8) := by
  unfold XDF1321_9 XDF1321_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_10 : Q.Le XDF1321_10 (LwS gDF1321 (UDF1321.drop 2501) (LDF1321.drop 2501) (ADF1321.drop 2501) 2501 250 XDF1321_9) := by
  unfold XDF1321_10 XDF1321_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_11 : Q.Le XDF1321_11 (LwS gDF1321 (UDF1321.drop 2751) (LDF1321.drop 2751) (ADF1321.drop 2751) 2751 250 XDF1321_10) := by
  unfold XDF1321_11 XDF1321_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_12 : Q.Le XDF1321_12 (LwS gDF1321 (UDF1321.drop 3001) (LDF1321.drop 3001) (ADF1321.drop 3001) 3001 250 XDF1321_11) := by
  unfold XDF1321_12 XDF1321_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_13 : Q.Le XDF1321_13 (LwS gDF1321 (UDF1321.drop 3251) (LDF1321.drop 3251) (ADF1321.drop 3251) 3251 250 XDF1321_12) := by
  unfold XDF1321_13 XDF1321_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_14 : Q.Le XDF1321_14 (LwS gDF1321 (UDF1321.drop 3501) (LDF1321.drop 3501) (ADF1321.drop 3501) 3501 250 XDF1321_13) := by
  unfold XDF1321_14 XDF1321_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1321_15 : Q.Le XDF1321_15 (LwS gDF1321 (UDF1321.drop 3751) (LDF1321.drop 3751) (ADF1321.drop 3751) 3751 212 XDF1321_14) := by
  unfold XDF1321_15 XDF1321_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
