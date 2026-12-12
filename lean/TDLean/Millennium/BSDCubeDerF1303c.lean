/-
  TDLean.Millennium.BSDCubeDerF1303c -- kernel checks `lwFDF1303_5` … `lwFDF1303_15` of `BSDCubeDerF1303` (generated; see `BSDCubeDerF1303`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1303a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1303_5 : Q.Le XDF1303_5 (LwS gDF1303 (UDF1303.drop 1251) (LDF1303.drop 1251) (ADF1303.drop 1251) 1251 250 XDF1303_4) := by
  unfold XDF1303_5 XDF1303_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_6 : Q.Le XDF1303_6 (LwS gDF1303 (UDF1303.drop 1501) (LDF1303.drop 1501) (ADF1303.drop 1501) 1501 250 XDF1303_5) := by
  unfold XDF1303_6 XDF1303_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_7 : Q.Le XDF1303_7 (LwS gDF1303 (UDF1303.drop 1751) (LDF1303.drop 1751) (ADF1303.drop 1751) 1751 250 XDF1303_6) := by
  unfold XDF1303_7 XDF1303_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_8 : Q.Le XDF1303_8 (LwS gDF1303 (UDF1303.drop 2001) (LDF1303.drop 2001) (ADF1303.drop 2001) 2001 250 XDF1303_7) := by
  unfold XDF1303_8 XDF1303_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_9 : Q.Le XDF1303_9 (LwS gDF1303 (UDF1303.drop 2251) (LDF1303.drop 2251) (ADF1303.drop 2251) 2251 250 XDF1303_8) := by
  unfold XDF1303_9 XDF1303_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_10 : Q.Le XDF1303_10 (LwS gDF1303 (UDF1303.drop 2501) (LDF1303.drop 2501) (ADF1303.drop 2501) 2501 250 XDF1303_9) := by
  unfold XDF1303_10 XDF1303_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_11 : Q.Le XDF1303_11 (LwS gDF1303 (UDF1303.drop 2751) (LDF1303.drop 2751) (ADF1303.drop 2751) 2751 250 XDF1303_10) := by
  unfold XDF1303_11 XDF1303_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_12 : Q.Le XDF1303_12 (LwS gDF1303 (UDF1303.drop 3001) (LDF1303.drop 3001) (ADF1303.drop 3001) 3001 250 XDF1303_11) := by
  unfold XDF1303_12 XDF1303_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_13 : Q.Le XDF1303_13 (LwS gDF1303 (UDF1303.drop 3251) (LDF1303.drop 3251) (ADF1303.drop 3251) 3251 250 XDF1303_12) := by
  unfold XDF1303_13 XDF1303_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_14 : Q.Le XDF1303_14 (LwS gDF1303 (UDF1303.drop 3501) (LDF1303.drop 3501) (ADF1303.drop 3501) 3501 250 XDF1303_13) := by
  unfold XDF1303_14 XDF1303_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_15 : Q.Le XDF1303_15 (LwS gDF1303 (UDF1303.drop 3751) (LDF1303.drop 3751) (ADF1303.drop 3751) 3751 158 XDF1303_14) := by
  unfold XDF1303_15 XDF1303_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
