/-
  TDLean.Millennium.BSDCubeDerF1327c -- kernel checks `lwFDF1327_8` … `lwFDF1327_27` of `BSDCubeDerF1327` (generated; see `BSDCubeDerF1327`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1327a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1327_8 : Q.Le XDF1327_8 (LwS gDF1327 (UDF1327.drop 2001) (LDF1327.drop 2001) (ADF1327.drop 2001) 2001 250 XDF1327_7) := by
  unfold XDF1327_8 XDF1327_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_9 : Q.Le XDF1327_9 (LwS gDF1327 (UDF1327.drop 2251) (LDF1327.drop 2251) (ADF1327.drop 2251) 2251 250 XDF1327_8) := by
  unfold XDF1327_9 XDF1327_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_10 : Q.Le XDF1327_10 (LwS gDF1327 (UDF1327.drop 2501) (LDF1327.drop 2501) (ADF1327.drop 2501) 2501 250 XDF1327_9) := by
  unfold XDF1327_10 XDF1327_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_11 : Q.Le XDF1327_11 (LwS gDF1327 (UDF1327.drop 2751) (LDF1327.drop 2751) (ADF1327.drop 2751) 2751 250 XDF1327_10) := by
  unfold XDF1327_11 XDF1327_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_12 : Q.Le XDF1327_12 (LwS gDF1327 (UDF1327.drop 3001) (LDF1327.drop 3001) (ADF1327.drop 3001) 3001 250 XDF1327_11) := by
  unfold XDF1327_12 XDF1327_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_13 : Q.Le XDF1327_13 (LwS gDF1327 (UDF1327.drop 3251) (LDF1327.drop 3251) (ADF1327.drop 3251) 3251 250 XDF1327_12) := by
  unfold XDF1327_13 XDF1327_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_14 : Q.Le XDF1327_14 (LwS gDF1327 (UDF1327.drop 3501) (LDF1327.drop 3501) (ADF1327.drop 3501) 3501 250 XDF1327_13) := by
  unfold XDF1327_14 XDF1327_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_15 : Q.Le XDF1327_15 (LwS gDF1327 (UDF1327.drop 3751) (LDF1327.drop 3751) (ADF1327.drop 3751) 3751 250 XDF1327_14) := by
  unfold XDF1327_15 XDF1327_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_16 : Q.Le XDF1327_16 (LwS gDF1327 (UDF1327.drop 4001) (LDF1327.drop 4001) (ADF1327.drop 4001) 4001 250 XDF1327_15) := by
  unfold XDF1327_16 XDF1327_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_17 : Q.Le XDF1327_17 (LwS gDF1327 (UDF1327.drop 4251) (LDF1327.drop 4251) (ADF1327.drop 4251) 4251 250 XDF1327_16) := by
  unfold XDF1327_17 XDF1327_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_18 : Q.Le XDF1327_18 (LwS gDF1327 (UDF1327.drop 4501) (LDF1327.drop 4501) (ADF1327.drop 4501) 4501 250 XDF1327_17) := by
  unfold XDF1327_18 XDF1327_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_19 : Q.Le XDF1327_19 (LwS gDF1327 (UDF1327.drop 4751) (LDF1327.drop 4751) (ADF1327.drop 4751) 4751 250 XDF1327_18) := by
  unfold XDF1327_19 XDF1327_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_20 : Q.Le XDF1327_20 (LwS gDF1327 (UDF1327.drop 5001) (LDF1327.drop 5001) (ADF1327.drop 5001) 5001 250 XDF1327_19) := by
  unfold XDF1327_20 XDF1327_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_21 : Q.Le XDF1327_21 (LwS gDF1327 (UDF1327.drop 5251) (LDF1327.drop 5251) (ADF1327.drop 5251) 5251 250 XDF1327_20) := by
  unfold XDF1327_21 XDF1327_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_22 : Q.Le XDF1327_22 (LwS gDF1327 (UDF1327.drop 5501) (LDF1327.drop 5501) (ADF1327.drop 5501) 5501 250 XDF1327_21) := by
  unfold XDF1327_22 XDF1327_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_23 : Q.Le XDF1327_23 (LwS gDF1327 (UDF1327.drop 5751) (LDF1327.drop 5751) (ADF1327.drop 5751) 5751 250 XDF1327_22) := by
  unfold XDF1327_23 XDF1327_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_24 : Q.Le XDF1327_24 (LwS gDF1327 (UDF1327.drop 6001) (LDF1327.drop 6001) (ADF1327.drop 6001) 6001 250 XDF1327_23) := by
  unfold XDF1327_24 XDF1327_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_25 : Q.Le XDF1327_25 (LwS gDF1327 (UDF1327.drop 6251) (LDF1327.drop 6251) (ADF1327.drop 6251) 6251 250 XDF1327_24) := by
  unfold XDF1327_25 XDF1327_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_26 : Q.Le XDF1327_26 (LwS gDF1327 (UDF1327.drop 6501) (LDF1327.drop 6501) (ADF1327.drop 6501) 6501 250 XDF1327_25) := by
  unfold XDF1327_26 XDF1327_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_27 : Q.Le XDF1327_27 (LwS gDF1327 (UDF1327.drop 6751) (LDF1327.drop 6751) (ADF1327.drop 6751) 6751 145 XDF1327_26) := by
  unfold XDF1327_27 XDF1327_26; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
