/-
  TDLean.Millennium.BSDCubeDerF1151c -- kernel checks `lwFDF1151_8` … `lwFDF1151_26` of `BSDCubeDerF1151` (generated; see `BSDCubeDerF1151`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1151a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1151_8 : Q.Le XDF1151_8 (LwS gDF1151 (UDF1151.drop 2001) (LDF1151.drop 2001) (ADF1151.drop 2001) 2001 250 XDF1151_7) := by
  unfold XDF1151_8 XDF1151_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_9 : Q.Le XDF1151_9 (LwS gDF1151 (UDF1151.drop 2251) (LDF1151.drop 2251) (ADF1151.drop 2251) 2251 250 XDF1151_8) := by
  unfold XDF1151_9 XDF1151_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_10 : Q.Le XDF1151_10 (LwS gDF1151 (UDF1151.drop 2501) (LDF1151.drop 2501) (ADF1151.drop 2501) 2501 250 XDF1151_9) := by
  unfold XDF1151_10 XDF1151_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_11 : Q.Le XDF1151_11 (LwS gDF1151 (UDF1151.drop 2751) (LDF1151.drop 2751) (ADF1151.drop 2751) 2751 250 XDF1151_10) := by
  unfold XDF1151_11 XDF1151_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_12 : Q.Le XDF1151_12 (LwS gDF1151 (UDF1151.drop 3001) (LDF1151.drop 3001) (ADF1151.drop 3001) 3001 250 XDF1151_11) := by
  unfold XDF1151_12 XDF1151_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_13 : Q.Le XDF1151_13 (LwS gDF1151 (UDF1151.drop 3251) (LDF1151.drop 3251) (ADF1151.drop 3251) 3251 250 XDF1151_12) := by
  unfold XDF1151_13 XDF1151_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_14 : Q.Le XDF1151_14 (LwS gDF1151 (UDF1151.drop 3501) (LDF1151.drop 3501) (ADF1151.drop 3501) 3501 250 XDF1151_13) := by
  unfold XDF1151_14 XDF1151_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_15 : Q.Le XDF1151_15 (LwS gDF1151 (UDF1151.drop 3751) (LDF1151.drop 3751) (ADF1151.drop 3751) 3751 250 XDF1151_14) := by
  unfold XDF1151_15 XDF1151_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_16 : Q.Le XDF1151_16 (LwS gDF1151 (UDF1151.drop 4001) (LDF1151.drop 4001) (ADF1151.drop 4001) 4001 250 XDF1151_15) := by
  unfold XDF1151_16 XDF1151_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_17 : Q.Le XDF1151_17 (LwS gDF1151 (UDF1151.drop 4251) (LDF1151.drop 4251) (ADF1151.drop 4251) 4251 250 XDF1151_16) := by
  unfold XDF1151_17 XDF1151_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_18 : Q.Le XDF1151_18 (LwS gDF1151 (UDF1151.drop 4501) (LDF1151.drop 4501) (ADF1151.drop 4501) 4501 250 XDF1151_17) := by
  unfold XDF1151_18 XDF1151_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_19 : Q.Le XDF1151_19 (LwS gDF1151 (UDF1151.drop 4751) (LDF1151.drop 4751) (ADF1151.drop 4751) 4751 250 XDF1151_18) := by
  unfold XDF1151_19 XDF1151_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_20 : Q.Le XDF1151_20 (LwS gDF1151 (UDF1151.drop 5001) (LDF1151.drop 5001) (ADF1151.drop 5001) 5001 250 XDF1151_19) := by
  unfold XDF1151_20 XDF1151_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_21 : Q.Le XDF1151_21 (LwS gDF1151 (UDF1151.drop 5251) (LDF1151.drop 5251) (ADF1151.drop 5251) 5251 250 XDF1151_20) := by
  unfold XDF1151_21 XDF1151_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_22 : Q.Le XDF1151_22 (LwS gDF1151 (UDF1151.drop 5501) (LDF1151.drop 5501) (ADF1151.drop 5501) 5501 250 XDF1151_21) := by
  unfold XDF1151_22 XDF1151_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_23 : Q.Le XDF1151_23 (LwS gDF1151 (UDF1151.drop 5751) (LDF1151.drop 5751) (ADF1151.drop 5751) 5751 250 XDF1151_22) := by
  unfold XDF1151_23 XDF1151_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_24 : Q.Le XDF1151_24 (LwS gDF1151 (UDF1151.drop 6001) (LDF1151.drop 6001) (ADF1151.drop 6001) 6001 250 XDF1151_23) := by
  unfold XDF1151_24 XDF1151_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_25 : Q.Le XDF1151_25 (LwS gDF1151 (UDF1151.drop 6251) (LDF1151.drop 6251) (ADF1151.drop 6251) 6251 250 XDF1151_24) := by
  unfold XDF1151_25 XDF1151_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_26 : Q.Le XDF1151_26 (LwS gDF1151 (UDF1151.drop 6501) (LDF1151.drop 6501) (ADF1151.drop 6501) 6501 78 XDF1151_25) := by
  unfold XDF1151_26 XDF1151_25; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
