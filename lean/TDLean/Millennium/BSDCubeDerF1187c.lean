/-
  TDLean.Millennium.BSDCubeDerF1187c -- kernel checks `lwFDF1187_8` … `lwFDF1187_24` of `BSDCubeDerF1187` (generated; see `BSDCubeDerF1187`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1187a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1187_8 : Q.Le XDF1187_8 (LwS gDF1187 (UDF1187.drop 2001) (LDF1187.drop 2001) (ADF1187.drop 2001) 2001 250 XDF1187_7) := by
  unfold XDF1187_8 XDF1187_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_9 : Q.Le XDF1187_9 (LwS gDF1187 (UDF1187.drop 2251) (LDF1187.drop 2251) (ADF1187.drop 2251) 2251 250 XDF1187_8) := by
  unfold XDF1187_9 XDF1187_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_10 : Q.Le XDF1187_10 (LwS gDF1187 (UDF1187.drop 2501) (LDF1187.drop 2501) (ADF1187.drop 2501) 2501 250 XDF1187_9) := by
  unfold XDF1187_10 XDF1187_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_11 : Q.Le XDF1187_11 (LwS gDF1187 (UDF1187.drop 2751) (LDF1187.drop 2751) (ADF1187.drop 2751) 2751 250 XDF1187_10) := by
  unfold XDF1187_11 XDF1187_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_12 : Q.Le XDF1187_12 (LwS gDF1187 (UDF1187.drop 3001) (LDF1187.drop 3001) (ADF1187.drop 3001) 3001 250 XDF1187_11) := by
  unfold XDF1187_12 XDF1187_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_13 : Q.Le XDF1187_13 (LwS gDF1187 (UDF1187.drop 3251) (LDF1187.drop 3251) (ADF1187.drop 3251) 3251 250 XDF1187_12) := by
  unfold XDF1187_13 XDF1187_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_14 : Q.Le XDF1187_14 (LwS gDF1187 (UDF1187.drop 3501) (LDF1187.drop 3501) (ADF1187.drop 3501) 3501 250 XDF1187_13) := by
  unfold XDF1187_14 XDF1187_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_15 : Q.Le XDF1187_15 (LwS gDF1187 (UDF1187.drop 3751) (LDF1187.drop 3751) (ADF1187.drop 3751) 3751 250 XDF1187_14) := by
  unfold XDF1187_15 XDF1187_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_16 : Q.Le XDF1187_16 (LwS gDF1187 (UDF1187.drop 4001) (LDF1187.drop 4001) (ADF1187.drop 4001) 4001 250 XDF1187_15) := by
  unfold XDF1187_16 XDF1187_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_17 : Q.Le XDF1187_17 (LwS gDF1187 (UDF1187.drop 4251) (LDF1187.drop 4251) (ADF1187.drop 4251) 4251 250 XDF1187_16) := by
  unfold XDF1187_17 XDF1187_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_18 : Q.Le XDF1187_18 (LwS gDF1187 (UDF1187.drop 4501) (LDF1187.drop 4501) (ADF1187.drop 4501) 4501 250 XDF1187_17) := by
  unfold XDF1187_18 XDF1187_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_19 : Q.Le XDF1187_19 (LwS gDF1187 (UDF1187.drop 4751) (LDF1187.drop 4751) (ADF1187.drop 4751) 4751 250 XDF1187_18) := by
  unfold XDF1187_19 XDF1187_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_20 : Q.Le XDF1187_20 (LwS gDF1187 (UDF1187.drop 5001) (LDF1187.drop 5001) (ADF1187.drop 5001) 5001 250 XDF1187_19) := by
  unfold XDF1187_20 XDF1187_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_21 : Q.Le XDF1187_21 (LwS gDF1187 (UDF1187.drop 5251) (LDF1187.drop 5251) (ADF1187.drop 5251) 5251 250 XDF1187_20) := by
  unfold XDF1187_21 XDF1187_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_22 : Q.Le XDF1187_22 (LwS gDF1187 (UDF1187.drop 5501) (LDF1187.drop 5501) (ADF1187.drop 5501) 5501 250 XDF1187_21) := by
  unfold XDF1187_22 XDF1187_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_23 : Q.Le XDF1187_23 (LwS gDF1187 (UDF1187.drop 5751) (LDF1187.drop 5751) (ADF1187.drop 5751) 5751 250 XDF1187_22) := by
  unfold XDF1187_23 XDF1187_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1187_24 : Q.Le XDF1187_24 (LwS gDF1187 (UDF1187.drop 6001) (LDF1187.drop 6001) (ADF1187.drop 6001) 6001 167 XDF1187_23) := by
  unfold XDF1187_24 XDF1187_23; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
