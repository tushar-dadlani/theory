/-
  TDLean.Millennium.BSDCubeDerF1291c -- kernel checks `lwFDF1291_8` … `lwFDF1291_26` of `BSDCubeDerF1291` (generated; see `BSDCubeDerF1291`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1291a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1291_8 : Q.Le XDF1291_8 (LwS gDF1291 (UDF1291.drop 2001) (LDF1291.drop 2001) (ADF1291.drop 2001) 2001 250 XDF1291_7) := by
  unfold XDF1291_8 XDF1291_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_9 : Q.Le XDF1291_9 (LwS gDF1291 (UDF1291.drop 2251) (LDF1291.drop 2251) (ADF1291.drop 2251) 2251 250 XDF1291_8) := by
  unfold XDF1291_9 XDF1291_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_10 : Q.Le XDF1291_10 (LwS gDF1291 (UDF1291.drop 2501) (LDF1291.drop 2501) (ADF1291.drop 2501) 2501 250 XDF1291_9) := by
  unfold XDF1291_10 XDF1291_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_11 : Q.Le XDF1291_11 (LwS gDF1291 (UDF1291.drop 2751) (LDF1291.drop 2751) (ADF1291.drop 2751) 2751 250 XDF1291_10) := by
  unfold XDF1291_11 XDF1291_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_12 : Q.Le XDF1291_12 (LwS gDF1291 (UDF1291.drop 3001) (LDF1291.drop 3001) (ADF1291.drop 3001) 3001 250 XDF1291_11) := by
  unfold XDF1291_12 XDF1291_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_13 : Q.Le XDF1291_13 (LwS gDF1291 (UDF1291.drop 3251) (LDF1291.drop 3251) (ADF1291.drop 3251) 3251 250 XDF1291_12) := by
  unfold XDF1291_13 XDF1291_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_14 : Q.Le XDF1291_14 (LwS gDF1291 (UDF1291.drop 3501) (LDF1291.drop 3501) (ADF1291.drop 3501) 3501 250 XDF1291_13) := by
  unfold XDF1291_14 XDF1291_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_15 : Q.Le XDF1291_15 (LwS gDF1291 (UDF1291.drop 3751) (LDF1291.drop 3751) (ADF1291.drop 3751) 3751 250 XDF1291_14) := by
  unfold XDF1291_15 XDF1291_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_16 : Q.Le XDF1291_16 (LwS gDF1291 (UDF1291.drop 4001) (LDF1291.drop 4001) (ADF1291.drop 4001) 4001 250 XDF1291_15) := by
  unfold XDF1291_16 XDF1291_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_17 : Q.Le XDF1291_17 (LwS gDF1291 (UDF1291.drop 4251) (LDF1291.drop 4251) (ADF1291.drop 4251) 4251 250 XDF1291_16) := by
  unfold XDF1291_17 XDF1291_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_18 : Q.Le XDF1291_18 (LwS gDF1291 (UDF1291.drop 4501) (LDF1291.drop 4501) (ADF1291.drop 4501) 4501 250 XDF1291_17) := by
  unfold XDF1291_18 XDF1291_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_19 : Q.Le XDF1291_19 (LwS gDF1291 (UDF1291.drop 4751) (LDF1291.drop 4751) (ADF1291.drop 4751) 4751 250 XDF1291_18) := by
  unfold XDF1291_19 XDF1291_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_20 : Q.Le XDF1291_20 (LwS gDF1291 (UDF1291.drop 5001) (LDF1291.drop 5001) (ADF1291.drop 5001) 5001 250 XDF1291_19) := by
  unfold XDF1291_20 XDF1291_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_21 : Q.Le XDF1291_21 (LwS gDF1291 (UDF1291.drop 5251) (LDF1291.drop 5251) (ADF1291.drop 5251) 5251 250 XDF1291_20) := by
  unfold XDF1291_21 XDF1291_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_22 : Q.Le XDF1291_22 (LwS gDF1291 (UDF1291.drop 5501) (LDF1291.drop 5501) (ADF1291.drop 5501) 5501 250 XDF1291_21) := by
  unfold XDF1291_22 XDF1291_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_23 : Q.Le XDF1291_23 (LwS gDF1291 (UDF1291.drop 5751) (LDF1291.drop 5751) (ADF1291.drop 5751) 5751 250 XDF1291_22) := by
  unfold XDF1291_23 XDF1291_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_24 : Q.Le XDF1291_24 (LwS gDF1291 (UDF1291.drop 6001) (LDF1291.drop 6001) (ADF1291.drop 6001) 6001 250 XDF1291_23) := by
  unfold XDF1291_24 XDF1291_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_25 : Q.Le XDF1291_25 (LwS gDF1291 (UDF1291.drop 6251) (LDF1291.drop 6251) (ADF1291.drop 6251) 6251 250 XDF1291_24) := by
  unfold XDF1291_25 XDF1291_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_26 : Q.Le XDF1291_26 (LwS gDF1291 (UDF1291.drop 6501) (LDF1291.drop 6501) (ADF1291.drop 6501) 6501 208 XDF1291_25) := by
  unfold XDF1291_26 XDF1291_25; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
