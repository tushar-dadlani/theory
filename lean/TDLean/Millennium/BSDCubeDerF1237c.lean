/-
  TDLean.Millennium.BSDCubeDerF1237c -- kernel checks `lwFDF1237_9` … `lwFDF1237_28` of `BSDCubeDerF1237` (generated; see `BSDCubeDerF1237`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1237a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1237_9 : Q.Le XDF1237_9 (LwS gDF1237 (UDF1237.drop 2251) (LDF1237.drop 2251) (ADF1237.drop 2251) 2251 250 XDF1237_8) := by
  unfold XDF1237_9 XDF1237_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_10 : Q.Le XDF1237_10 (LwS gDF1237 (UDF1237.drop 2501) (LDF1237.drop 2501) (ADF1237.drop 2501) 2501 250 XDF1237_9) := by
  unfold XDF1237_10 XDF1237_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_11 : Q.Le XDF1237_11 (LwS gDF1237 (UDF1237.drop 2751) (LDF1237.drop 2751) (ADF1237.drop 2751) 2751 250 XDF1237_10) := by
  unfold XDF1237_11 XDF1237_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_12 : Q.Le XDF1237_12 (LwS gDF1237 (UDF1237.drop 3001) (LDF1237.drop 3001) (ADF1237.drop 3001) 3001 250 XDF1237_11) := by
  unfold XDF1237_12 XDF1237_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_13 : Q.Le XDF1237_13 (LwS gDF1237 (UDF1237.drop 3251) (LDF1237.drop 3251) (ADF1237.drop 3251) 3251 250 XDF1237_12) := by
  unfold XDF1237_13 XDF1237_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_14 : Q.Le XDF1237_14 (LwS gDF1237 (UDF1237.drop 3501) (LDF1237.drop 3501) (ADF1237.drop 3501) 3501 250 XDF1237_13) := by
  unfold XDF1237_14 XDF1237_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_15 : Q.Le XDF1237_15 (LwS gDF1237 (UDF1237.drop 3751) (LDF1237.drop 3751) (ADF1237.drop 3751) 3751 250 XDF1237_14) := by
  unfold XDF1237_15 XDF1237_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_16 : Q.Le XDF1237_16 (LwS gDF1237 (UDF1237.drop 4001) (LDF1237.drop 4001) (ADF1237.drop 4001) 4001 250 XDF1237_15) := by
  unfold XDF1237_16 XDF1237_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_17 : Q.Le XDF1237_17 (LwS gDF1237 (UDF1237.drop 4251) (LDF1237.drop 4251) (ADF1237.drop 4251) 4251 250 XDF1237_16) := by
  unfold XDF1237_17 XDF1237_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_18 : Q.Le XDF1237_18 (LwS gDF1237 (UDF1237.drop 4501) (LDF1237.drop 4501) (ADF1237.drop 4501) 4501 250 XDF1237_17) := by
  unfold XDF1237_18 XDF1237_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_19 : Q.Le XDF1237_19 (LwS gDF1237 (UDF1237.drop 4751) (LDF1237.drop 4751) (ADF1237.drop 4751) 4751 250 XDF1237_18) := by
  unfold XDF1237_19 XDF1237_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_20 : Q.Le XDF1237_20 (LwS gDF1237 (UDF1237.drop 5001) (LDF1237.drop 5001) (ADF1237.drop 5001) 5001 250 XDF1237_19) := by
  unfold XDF1237_20 XDF1237_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_21 : Q.Le XDF1237_21 (LwS gDF1237 (UDF1237.drop 5251) (LDF1237.drop 5251) (ADF1237.drop 5251) 5251 250 XDF1237_20) := by
  unfold XDF1237_21 XDF1237_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_22 : Q.Le XDF1237_22 (LwS gDF1237 (UDF1237.drop 5501) (LDF1237.drop 5501) (ADF1237.drop 5501) 5501 250 XDF1237_21) := by
  unfold XDF1237_22 XDF1237_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_23 : Q.Le XDF1237_23 (LwS gDF1237 (UDF1237.drop 5751) (LDF1237.drop 5751) (ADF1237.drop 5751) 5751 250 XDF1237_22) := by
  unfold XDF1237_23 XDF1237_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_24 : Q.Le XDF1237_24 (LwS gDF1237 (UDF1237.drop 6001) (LDF1237.drop 6001) (ADF1237.drop 6001) 6001 250 XDF1237_23) := by
  unfold XDF1237_24 XDF1237_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_25 : Q.Le XDF1237_25 (LwS gDF1237 (UDF1237.drop 6251) (LDF1237.drop 6251) (ADF1237.drop 6251) 6251 250 XDF1237_24) := by
  unfold XDF1237_25 XDF1237_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_26 : Q.Le XDF1237_26 (LwS gDF1237 (UDF1237.drop 6501) (LDF1237.drop 6501) (ADF1237.drop 6501) 6501 250 XDF1237_25) := by
  unfold XDF1237_26 XDF1237_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_27 : Q.Le XDF1237_27 (LwS gDF1237 (UDF1237.drop 6751) (LDF1237.drop 6751) (ADF1237.drop 6751) 6751 250 XDF1237_26) := by
  unfold XDF1237_27 XDF1237_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_28 : Q.Le XDF1237_28 (LwS gDF1237 (UDF1237.drop 7001) (LDF1237.drop 7001) (ADF1237.drop 7001) 7001 70 XDF1237_27) := by
  unfold XDF1237_28 XDF1237_27; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
