/-
  TDLean.Millennium.BSDCubeDerF1093c -- kernel checks `lwFDF1093_7` … `lwFDF1093_22` of `BSDCubeDerF1093` (generated; see `BSDCubeDerF1093`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1093a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1093_7 : Q.Le XDF1093_7 (LwS gDF1093 (UDF1093.drop 1751) (LDF1093.drop 1751) (ADF1093.drop 1751) 1751 250 XDF1093_6) := by
  unfold XDF1093_7 XDF1093_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_8 : Q.Le XDF1093_8 (LwS gDF1093 (UDF1093.drop 2001) (LDF1093.drop 2001) (ADF1093.drop 2001) 2001 250 XDF1093_7) := by
  unfold XDF1093_8 XDF1093_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_9 : Q.Le XDF1093_9 (LwS gDF1093 (UDF1093.drop 2251) (LDF1093.drop 2251) (ADF1093.drop 2251) 2251 250 XDF1093_8) := by
  unfold XDF1093_9 XDF1093_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_10 : Q.Le XDF1093_10 (LwS gDF1093 (UDF1093.drop 2501) (LDF1093.drop 2501) (ADF1093.drop 2501) 2501 250 XDF1093_9) := by
  unfold XDF1093_10 XDF1093_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_11 : Q.Le XDF1093_11 (LwS gDF1093 (UDF1093.drop 2751) (LDF1093.drop 2751) (ADF1093.drop 2751) 2751 250 XDF1093_10) := by
  unfold XDF1093_11 XDF1093_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_12 : Q.Le XDF1093_12 (LwS gDF1093 (UDF1093.drop 3001) (LDF1093.drop 3001) (ADF1093.drop 3001) 3001 250 XDF1093_11) := by
  unfold XDF1093_12 XDF1093_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_13 : Q.Le XDF1093_13 (LwS gDF1093 (UDF1093.drop 3251) (LDF1093.drop 3251) (ADF1093.drop 3251) 3251 250 XDF1093_12) := by
  unfold XDF1093_13 XDF1093_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_14 : Q.Le XDF1093_14 (LwS gDF1093 (UDF1093.drop 3501) (LDF1093.drop 3501) (ADF1093.drop 3501) 3501 250 XDF1093_13) := by
  unfold XDF1093_14 XDF1093_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_15 : Q.Le XDF1093_15 (LwS gDF1093 (UDF1093.drop 3751) (LDF1093.drop 3751) (ADF1093.drop 3751) 3751 250 XDF1093_14) := by
  unfold XDF1093_15 XDF1093_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_16 : Q.Le XDF1093_16 (LwS gDF1093 (UDF1093.drop 4001) (LDF1093.drop 4001) (ADF1093.drop 4001) 4001 250 XDF1093_15) := by
  unfold XDF1093_16 XDF1093_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_17 : Q.Le XDF1093_17 (LwS gDF1093 (UDF1093.drop 4251) (LDF1093.drop 4251) (ADF1093.drop 4251) 4251 250 XDF1093_16) := by
  unfold XDF1093_17 XDF1093_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_18 : Q.Le XDF1093_18 (LwS gDF1093 (UDF1093.drop 4501) (LDF1093.drop 4501) (ADF1093.drop 4501) 4501 250 XDF1093_17) := by
  unfold XDF1093_18 XDF1093_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_19 : Q.Le XDF1093_19 (LwS gDF1093 (UDF1093.drop 4751) (LDF1093.drop 4751) (ADF1093.drop 4751) 4751 250 XDF1093_18) := by
  unfold XDF1093_19 XDF1093_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_20 : Q.Le XDF1093_20 (LwS gDF1093 (UDF1093.drop 5001) (LDF1093.drop 5001) (ADF1093.drop 5001) 5001 250 XDF1093_19) := by
  unfold XDF1093_20 XDF1093_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_21 : Q.Le XDF1093_21 (LwS gDF1093 (UDF1093.drop 5251) (LDF1093.drop 5251) (ADF1093.drop 5251) 5251 250 XDF1093_20) := by
  unfold XDF1093_21 XDF1093_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_22 : Q.Le XDF1093_22 (LwS gDF1093 (UDF1093.drop 5501) (LDF1093.drop 5501) (ADF1093.drop 5501) 5501 179 XDF1093_21) := by
  unfold XDF1093_22 XDF1093_21; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
