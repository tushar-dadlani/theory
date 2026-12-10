/-
  TDLean.Millennium.BSDCubeDerF607c -- kernel checks `lwFDF607_6` … `lwFDF607_20` of `BSDCubeDerF607` (generated; see `BSDCubeDerF607`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF607a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF607_6 : Q.Le XDF607_6 (LwS gDF607 (UDF607.drop 1501) (LDF607.drop 1501) (ADF607.drop 1501) 1501 250 XDF607_5) := by
  unfold XDF607_6 XDF607_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_7 : Q.Le XDF607_7 (LwS gDF607 (UDF607.drop 1751) (LDF607.drop 1751) (ADF607.drop 1751) 1751 250 XDF607_6) := by
  unfold XDF607_7 XDF607_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_8 : Q.Le XDF607_8 (LwS gDF607 (UDF607.drop 2001) (LDF607.drop 2001) (ADF607.drop 2001) 2001 250 XDF607_7) := by
  unfold XDF607_8 XDF607_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_9 : Q.Le XDF607_9 (LwS gDF607 (UDF607.drop 2251) (LDF607.drop 2251) (ADF607.drop 2251) 2251 250 XDF607_8) := by
  unfold XDF607_9 XDF607_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_10 : Q.Le XDF607_10 (LwS gDF607 (UDF607.drop 2501) (LDF607.drop 2501) (ADF607.drop 2501) 2501 250 XDF607_9) := by
  unfold XDF607_10 XDF607_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_11 : Q.Le XDF607_11 (LwS gDF607 (UDF607.drop 2751) (LDF607.drop 2751) (ADF607.drop 2751) 2751 250 XDF607_10) := by
  unfold XDF607_11 XDF607_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_12 : Q.Le XDF607_12 (LwS gDF607 (UDF607.drop 3001) (LDF607.drop 3001) (ADF607.drop 3001) 3001 250 XDF607_11) := by
  unfold XDF607_12 XDF607_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_13 : Q.Le XDF607_13 (LwS gDF607 (UDF607.drop 3251) (LDF607.drop 3251) (ADF607.drop 3251) 3251 250 XDF607_12) := by
  unfold XDF607_13 XDF607_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_14 : Q.Le XDF607_14 (LwS gDF607 (UDF607.drop 3501) (LDF607.drop 3501) (ADF607.drop 3501) 3501 250 XDF607_13) := by
  unfold XDF607_14 XDF607_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_15 : Q.Le XDF607_15 (LwS gDF607 (UDF607.drop 3751) (LDF607.drop 3751) (ADF607.drop 3751) 3751 250 XDF607_14) := by
  unfold XDF607_15 XDF607_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_16 : Q.Le XDF607_16 (LwS gDF607 (UDF607.drop 4001) (LDF607.drop 4001) (ADF607.drop 4001) 4001 250 XDF607_15) := by
  unfold XDF607_16 XDF607_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_17 : Q.Le XDF607_17 (LwS gDF607 (UDF607.drop 4251) (LDF607.drop 4251) (ADF607.drop 4251) 4251 250 XDF607_16) := by
  unfold XDF607_17 XDF607_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_18 : Q.Le XDF607_18 (LwS gDF607 (UDF607.drop 4501) (LDF607.drop 4501) (ADF607.drop 4501) 4501 250 XDF607_17) := by
  unfold XDF607_18 XDF607_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_19 : Q.Le XDF607_19 (LwS gDF607 (UDF607.drop 4751) (LDF607.drop 4751) (ADF607.drop 4751) 4751 250 XDF607_18) := by
  unfold XDF607_19 XDF607_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF607_20 : Q.Le XDF607_20 (LwS gDF607 (UDF607.drop 5001) (LDF607.drop 5001) (ADF607.drop 5001) 5001 46 XDF607_19) := by
  unfold XDF607_20 XDF607_19; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
