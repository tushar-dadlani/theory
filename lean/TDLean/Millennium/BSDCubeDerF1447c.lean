/-
  TDLean.Millennium.BSDCubeDerF1447c -- kernel checks `lwFDF1447_6` … `lwFDF1447_19` of `BSDCubeDerF1447` (generated; see `BSDCubeDerF1447`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1447a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1447_6 : Q.Le XDF1447_6 (LwS gDF1447 (UDF1447.drop 1501) (LDF1447.drop 1501) (ADF1447.drop 1501) 1501 250 XDF1447_5) := by
  unfold XDF1447_6 XDF1447_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_7 : Q.Le XDF1447_7 (LwS gDF1447 (UDF1447.drop 1751) (LDF1447.drop 1751) (ADF1447.drop 1751) 1751 250 XDF1447_6) := by
  unfold XDF1447_7 XDF1447_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_8 : Q.Le XDF1447_8 (LwS gDF1447 (UDF1447.drop 2001) (LDF1447.drop 2001) (ADF1447.drop 2001) 2001 250 XDF1447_7) := by
  unfold XDF1447_8 XDF1447_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_9 : Q.Le XDF1447_9 (LwS gDF1447 (UDF1447.drop 2251) (LDF1447.drop 2251) (ADF1447.drop 2251) 2251 250 XDF1447_8) := by
  unfold XDF1447_9 XDF1447_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_10 : Q.Le XDF1447_10 (LwS gDF1447 (UDF1447.drop 2501) (LDF1447.drop 2501) (ADF1447.drop 2501) 2501 250 XDF1447_9) := by
  unfold XDF1447_10 XDF1447_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_11 : Q.Le XDF1447_11 (LwS gDF1447 (UDF1447.drop 2751) (LDF1447.drop 2751) (ADF1447.drop 2751) 2751 250 XDF1447_10) := by
  unfold XDF1447_11 XDF1447_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_12 : Q.Le XDF1447_12 (LwS gDF1447 (UDF1447.drop 3001) (LDF1447.drop 3001) (ADF1447.drop 3001) 3001 250 XDF1447_11) := by
  unfold XDF1447_12 XDF1447_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_13 : Q.Le XDF1447_13 (LwS gDF1447 (UDF1447.drop 3251) (LDF1447.drop 3251) (ADF1447.drop 3251) 3251 250 XDF1447_12) := by
  unfold XDF1447_13 XDF1447_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_14 : Q.Le XDF1447_14 (LwS gDF1447 (UDF1447.drop 3501) (LDF1447.drop 3501) (ADF1447.drop 3501) 3501 250 XDF1447_13) := by
  unfold XDF1447_14 XDF1447_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_15 : Q.Le XDF1447_15 (LwS gDF1447 (UDF1447.drop 3751) (LDF1447.drop 3751) (ADF1447.drop 3751) 3751 250 XDF1447_14) := by
  unfold XDF1447_15 XDF1447_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_16 : Q.Le XDF1447_16 (LwS gDF1447 (UDF1447.drop 4001) (LDF1447.drop 4001) (ADF1447.drop 4001) 4001 250 XDF1447_15) := by
  unfold XDF1447_16 XDF1447_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_17 : Q.Le XDF1447_17 (LwS gDF1447 (UDF1447.drop 4251) (LDF1447.drop 4251) (ADF1447.drop 4251) 4251 250 XDF1447_16) := by
  unfold XDF1447_17 XDF1447_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_18 : Q.Le XDF1447_18 (LwS gDF1447 (UDF1447.drop 4501) (LDF1447.drop 4501) (ADF1447.drop 4501) 4501 250 XDF1447_17) := by
  unfold XDF1447_18 XDF1447_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_19 : Q.Le XDF1447_19 (LwS gDF1447 (UDF1447.drop 4751) (LDF1447.drop 4751) (ADF1447.drop 4751) 4751 25 XDF1447_18) := by
  unfold XDF1447_19 XDF1447_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
