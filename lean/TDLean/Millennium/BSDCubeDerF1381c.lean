/-
  TDLean.Millennium.BSDCubeDerF1381c -- kernel checks `lwFDF1381_3` … `lwFDF1381_19` of `BSDCubeDerF1381` (generated; see `BSDCubeDerF1381`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1381a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1381_3 : Q.Le XDF1381_3 (LwS gDF1381 (UDF1381.drop 751) (LDF1381.drop 751) (ADF1381.drop 751) 751 250 XDF1381_2) := by
  unfold XDF1381_3 XDF1381_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_4 : Q.Le XDF1381_4 (LwS gDF1381 (UDF1381.drop 1001) (LDF1381.drop 1001) (ADF1381.drop 1001) 1001 250 XDF1381_3) := by
  unfold XDF1381_4 XDF1381_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_5 : Q.Le XDF1381_5 (LwS gDF1381 (UDF1381.drop 1251) (LDF1381.drop 1251) (ADF1381.drop 1251) 1251 250 XDF1381_4) := by
  unfold XDF1381_5 XDF1381_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_6 : Q.Le XDF1381_6 (LwS gDF1381 (UDF1381.drop 1501) (LDF1381.drop 1501) (ADF1381.drop 1501) 1501 250 XDF1381_5) := by
  unfold XDF1381_6 XDF1381_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_7 : Q.Le XDF1381_7 (LwS gDF1381 (UDF1381.drop 1751) (LDF1381.drop 1751) (ADF1381.drop 1751) 1751 250 XDF1381_6) := by
  unfold XDF1381_7 XDF1381_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_8 : Q.Le XDF1381_8 (LwS gDF1381 (UDF1381.drop 2001) (LDF1381.drop 2001) (ADF1381.drop 2001) 2001 250 XDF1381_7) := by
  unfold XDF1381_8 XDF1381_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_9 : Q.Le XDF1381_9 (LwS gDF1381 (UDF1381.drop 2251) (LDF1381.drop 2251) (ADF1381.drop 2251) 2251 250 XDF1381_8) := by
  unfold XDF1381_9 XDF1381_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_10 : Q.Le XDF1381_10 (LwS gDF1381 (UDF1381.drop 2501) (LDF1381.drop 2501) (ADF1381.drop 2501) 2501 250 XDF1381_9) := by
  unfold XDF1381_10 XDF1381_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_11 : Q.Le XDF1381_11 (LwS gDF1381 (UDF1381.drop 2751) (LDF1381.drop 2751) (ADF1381.drop 2751) 2751 250 XDF1381_10) := by
  unfold XDF1381_11 XDF1381_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_12 : Q.Le XDF1381_12 (LwS gDF1381 (UDF1381.drop 3001) (LDF1381.drop 3001) (ADF1381.drop 3001) 3001 250 XDF1381_11) := by
  unfold XDF1381_12 XDF1381_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_13 : Q.Le XDF1381_13 (LwS gDF1381 (UDF1381.drop 3251) (LDF1381.drop 3251) (ADF1381.drop 3251) 3251 250 XDF1381_12) := by
  unfold XDF1381_13 XDF1381_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_14 : Q.Le XDF1381_14 (LwS gDF1381 (UDF1381.drop 3501) (LDF1381.drop 3501) (ADF1381.drop 3501) 3501 250 XDF1381_13) := by
  unfold XDF1381_14 XDF1381_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_15 : Q.Le XDF1381_15 (LwS gDF1381 (UDF1381.drop 3751) (LDF1381.drop 3751) (ADF1381.drop 3751) 3751 250 XDF1381_14) := by
  unfold XDF1381_15 XDF1381_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_16 : Q.Le XDF1381_16 (LwS gDF1381 (UDF1381.drop 4001) (LDF1381.drop 4001) (ADF1381.drop 4001) 4001 250 XDF1381_15) := by
  unfold XDF1381_16 XDF1381_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_17 : Q.Le XDF1381_17 (LwS gDF1381 (UDF1381.drop 4251) (LDF1381.drop 4251) (ADF1381.drop 4251) 4251 250 XDF1381_16) := by
  unfold XDF1381_17 XDF1381_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_18 : Q.Le XDF1381_18 (LwS gDF1381 (UDF1381.drop 4501) (LDF1381.drop 4501) (ADF1381.drop 4501) 4501 250 XDF1381_17) := by
  unfold XDF1381_18 XDF1381_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_19 : Q.Le XDF1381_19 (LwS gDF1381 (UDF1381.drop 4751) (LDF1381.drop 4751) (ADF1381.drop 4751) 4751 250 XDF1381_18) := by
  unfold XDF1381_19 XDF1381_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
