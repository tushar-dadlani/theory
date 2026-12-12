/-
  TDLean.Millennium.BSDCubeDerF1201c -- kernel checks `lwFDF1201_7` … `lwFDF1201_24` of `BSDCubeDerF1201` (generated; see `BSDCubeDerF1201`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1201a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1201_7 : Q.Le XDF1201_7 (LwS gDF1201 (UDF1201.drop 1751) (LDF1201.drop 1751) (ADF1201.drop 1751) 1751 250 XDF1201_6) := by
  unfold XDF1201_7 XDF1201_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_8 : Q.Le XDF1201_8 (LwS gDF1201 (UDF1201.drop 2001) (LDF1201.drop 2001) (ADF1201.drop 2001) 2001 250 XDF1201_7) := by
  unfold XDF1201_8 XDF1201_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_9 : Q.Le XDF1201_9 (LwS gDF1201 (UDF1201.drop 2251) (LDF1201.drop 2251) (ADF1201.drop 2251) 2251 250 XDF1201_8) := by
  unfold XDF1201_9 XDF1201_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_10 : Q.Le XDF1201_10 (LwS gDF1201 (UDF1201.drop 2501) (LDF1201.drop 2501) (ADF1201.drop 2501) 2501 250 XDF1201_9) := by
  unfold XDF1201_10 XDF1201_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_11 : Q.Le XDF1201_11 (LwS gDF1201 (UDF1201.drop 2751) (LDF1201.drop 2751) (ADF1201.drop 2751) 2751 250 XDF1201_10) := by
  unfold XDF1201_11 XDF1201_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_12 : Q.Le XDF1201_12 (LwS gDF1201 (UDF1201.drop 3001) (LDF1201.drop 3001) (ADF1201.drop 3001) 3001 250 XDF1201_11) := by
  unfold XDF1201_12 XDF1201_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_13 : Q.Le XDF1201_13 (LwS gDF1201 (UDF1201.drop 3251) (LDF1201.drop 3251) (ADF1201.drop 3251) 3251 250 XDF1201_12) := by
  unfold XDF1201_13 XDF1201_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_14 : Q.Le XDF1201_14 (LwS gDF1201 (UDF1201.drop 3501) (LDF1201.drop 3501) (ADF1201.drop 3501) 3501 250 XDF1201_13) := by
  unfold XDF1201_14 XDF1201_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_15 : Q.Le XDF1201_15 (LwS gDF1201 (UDF1201.drop 3751) (LDF1201.drop 3751) (ADF1201.drop 3751) 3751 250 XDF1201_14) := by
  unfold XDF1201_15 XDF1201_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_16 : Q.Le XDF1201_16 (LwS gDF1201 (UDF1201.drop 4001) (LDF1201.drop 4001) (ADF1201.drop 4001) 4001 250 XDF1201_15) := by
  unfold XDF1201_16 XDF1201_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_17 : Q.Le XDF1201_17 (LwS gDF1201 (UDF1201.drop 4251) (LDF1201.drop 4251) (ADF1201.drop 4251) 4251 250 XDF1201_16) := by
  unfold XDF1201_17 XDF1201_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_18 : Q.Le XDF1201_18 (LwS gDF1201 (UDF1201.drop 4501) (LDF1201.drop 4501) (ADF1201.drop 4501) 4501 250 XDF1201_17) := by
  unfold XDF1201_18 XDF1201_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_19 : Q.Le XDF1201_19 (LwS gDF1201 (UDF1201.drop 4751) (LDF1201.drop 4751) (ADF1201.drop 4751) 4751 250 XDF1201_18) := by
  unfold XDF1201_19 XDF1201_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_20 : Q.Le XDF1201_20 (LwS gDF1201 (UDF1201.drop 5001) (LDF1201.drop 5001) (ADF1201.drop 5001) 5001 250 XDF1201_19) := by
  unfold XDF1201_20 XDF1201_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_21 : Q.Le XDF1201_21 (LwS gDF1201 (UDF1201.drop 5251) (LDF1201.drop 5251) (ADF1201.drop 5251) 5251 250 XDF1201_20) := by
  unfold XDF1201_21 XDF1201_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_22 : Q.Le XDF1201_22 (LwS gDF1201 (UDF1201.drop 5501) (LDF1201.drop 5501) (ADF1201.drop 5501) 5501 250 XDF1201_21) := by
  unfold XDF1201_22 XDF1201_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_23 : Q.Le XDF1201_23 (LwS gDF1201 (UDF1201.drop 5751) (LDF1201.drop 5751) (ADF1201.drop 5751) 5751 250 XDF1201_22) := by
  unfold XDF1201_23 XDF1201_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_24 : Q.Le XDF1201_24 (LwS gDF1201 (UDF1201.drop 6001) (LDF1201.drop 6001) (ADF1201.drop 6001) 6001 240 XDF1201_23) := by
  unfold XDF1201_24 XDF1201_23; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
