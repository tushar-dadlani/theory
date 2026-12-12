/-
  TDLean.Millennium.BSDCubeDerF1277c -- kernel checks `lwFDF1277_8` … `lwFDF1277_26` of `BSDCubeDerF1277` (generated; see `BSDCubeDerF1277`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1277a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1277_8 : Q.Le XDF1277_8 (LwS gDF1277 (UDF1277.drop 2001) (LDF1277.drop 2001) (ADF1277.drop 2001) 2001 250 XDF1277_7) := by
  unfold XDF1277_8 XDF1277_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_9 : Q.Le XDF1277_9 (LwS gDF1277 (UDF1277.drop 2251) (LDF1277.drop 2251) (ADF1277.drop 2251) 2251 250 XDF1277_8) := by
  unfold XDF1277_9 XDF1277_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_10 : Q.Le XDF1277_10 (LwS gDF1277 (UDF1277.drop 2501) (LDF1277.drop 2501) (ADF1277.drop 2501) 2501 250 XDF1277_9) := by
  unfold XDF1277_10 XDF1277_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_11 : Q.Le XDF1277_11 (LwS gDF1277 (UDF1277.drop 2751) (LDF1277.drop 2751) (ADF1277.drop 2751) 2751 250 XDF1277_10) := by
  unfold XDF1277_11 XDF1277_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_12 : Q.Le XDF1277_12 (LwS gDF1277 (UDF1277.drop 3001) (LDF1277.drop 3001) (ADF1277.drop 3001) 3001 250 XDF1277_11) := by
  unfold XDF1277_12 XDF1277_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_13 : Q.Le XDF1277_13 (LwS gDF1277 (UDF1277.drop 3251) (LDF1277.drop 3251) (ADF1277.drop 3251) 3251 250 XDF1277_12) := by
  unfold XDF1277_13 XDF1277_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_14 : Q.Le XDF1277_14 (LwS gDF1277 (UDF1277.drop 3501) (LDF1277.drop 3501) (ADF1277.drop 3501) 3501 250 XDF1277_13) := by
  unfold XDF1277_14 XDF1277_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_15 : Q.Le XDF1277_15 (LwS gDF1277 (UDF1277.drop 3751) (LDF1277.drop 3751) (ADF1277.drop 3751) 3751 250 XDF1277_14) := by
  unfold XDF1277_15 XDF1277_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_16 : Q.Le XDF1277_16 (LwS gDF1277 (UDF1277.drop 4001) (LDF1277.drop 4001) (ADF1277.drop 4001) 4001 250 XDF1277_15) := by
  unfold XDF1277_16 XDF1277_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_17 : Q.Le XDF1277_17 (LwS gDF1277 (UDF1277.drop 4251) (LDF1277.drop 4251) (ADF1277.drop 4251) 4251 250 XDF1277_16) := by
  unfold XDF1277_17 XDF1277_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_18 : Q.Le XDF1277_18 (LwS gDF1277 (UDF1277.drop 4501) (LDF1277.drop 4501) (ADF1277.drop 4501) 4501 250 XDF1277_17) := by
  unfold XDF1277_18 XDF1277_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_19 : Q.Le XDF1277_19 (LwS gDF1277 (UDF1277.drop 4751) (LDF1277.drop 4751) (ADF1277.drop 4751) 4751 250 XDF1277_18) := by
  unfold XDF1277_19 XDF1277_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_20 : Q.Le XDF1277_20 (LwS gDF1277 (UDF1277.drop 5001) (LDF1277.drop 5001) (ADF1277.drop 5001) 5001 250 XDF1277_19) := by
  unfold XDF1277_20 XDF1277_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_21 : Q.Le XDF1277_21 (LwS gDF1277 (UDF1277.drop 5251) (LDF1277.drop 5251) (ADF1277.drop 5251) 5251 250 XDF1277_20) := by
  unfold XDF1277_21 XDF1277_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_22 : Q.Le XDF1277_22 (LwS gDF1277 (UDF1277.drop 5501) (LDF1277.drop 5501) (ADF1277.drop 5501) 5501 250 XDF1277_21) := by
  unfold XDF1277_22 XDF1277_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_23 : Q.Le XDF1277_23 (LwS gDF1277 (UDF1277.drop 5751) (LDF1277.drop 5751) (ADF1277.drop 5751) 5751 250 XDF1277_22) := by
  unfold XDF1277_23 XDF1277_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_24 : Q.Le XDF1277_24 (LwS gDF1277 (UDF1277.drop 6001) (LDF1277.drop 6001) (ADF1277.drop 6001) 6001 250 XDF1277_23) := by
  unfold XDF1277_24 XDF1277_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_25 : Q.Le XDF1277_25 (LwS gDF1277 (UDF1277.drop 6251) (LDF1277.drop 6251) (ADF1277.drop 6251) 6251 250 XDF1277_24) := by
  unfold XDF1277_25 XDF1277_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_26 : Q.Le XDF1277_26 (LwS gDF1277 (UDF1277.drop 6501) (LDF1277.drop 6501) (ADF1277.drop 6501) 6501 135 XDF1277_25) := by
  unfold XDF1277_26 XDF1277_25; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
