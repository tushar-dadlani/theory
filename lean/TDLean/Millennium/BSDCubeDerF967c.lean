/-
  TDLean.Millennium.BSDCubeDerF967c -- kernel checks `lwFDF967_6` … `lwFDF967_20` of `BSDCubeDerF967` (generated; see `BSDCubeDerF967`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF967a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF967_6 : Q.Le XDF967_6 (LwS gDF967 (UDF967.drop 1501) (LDF967.drop 1501) (ADF967.drop 1501) 1501 250 XDF967_5) := by
  unfold XDF967_6 XDF967_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_7 : Q.Le XDF967_7 (LwS gDF967 (UDF967.drop 1751) (LDF967.drop 1751) (ADF967.drop 1751) 1751 250 XDF967_6) := by
  unfold XDF967_7 XDF967_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_8 : Q.Le XDF967_8 (LwS gDF967 (UDF967.drop 2001) (LDF967.drop 2001) (ADF967.drop 2001) 2001 250 XDF967_7) := by
  unfold XDF967_8 XDF967_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_9 : Q.Le XDF967_9 (LwS gDF967 (UDF967.drop 2251) (LDF967.drop 2251) (ADF967.drop 2251) 2251 250 XDF967_8) := by
  unfold XDF967_9 XDF967_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_10 : Q.Le XDF967_10 (LwS gDF967 (UDF967.drop 2501) (LDF967.drop 2501) (ADF967.drop 2501) 2501 250 XDF967_9) := by
  unfold XDF967_10 XDF967_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_11 : Q.Le XDF967_11 (LwS gDF967 (UDF967.drop 2751) (LDF967.drop 2751) (ADF967.drop 2751) 2751 250 XDF967_10) := by
  unfold XDF967_11 XDF967_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_12 : Q.Le XDF967_12 (LwS gDF967 (UDF967.drop 3001) (LDF967.drop 3001) (ADF967.drop 3001) 3001 250 XDF967_11) := by
  unfold XDF967_12 XDF967_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_13 : Q.Le XDF967_13 (LwS gDF967 (UDF967.drop 3251) (LDF967.drop 3251) (ADF967.drop 3251) 3251 250 XDF967_12) := by
  unfold XDF967_13 XDF967_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_14 : Q.Le XDF967_14 (LwS gDF967 (UDF967.drop 3501) (LDF967.drop 3501) (ADF967.drop 3501) 3501 250 XDF967_13) := by
  unfold XDF967_14 XDF967_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_15 : Q.Le XDF967_15 (LwS gDF967 (UDF967.drop 3751) (LDF967.drop 3751) (ADF967.drop 3751) 3751 250 XDF967_14) := by
  unfold XDF967_15 XDF967_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_16 : Q.Le XDF967_16 (LwS gDF967 (UDF967.drop 4001) (LDF967.drop 4001) (ADF967.drop 4001) 4001 250 XDF967_15) := by
  unfold XDF967_16 XDF967_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_17 : Q.Le XDF967_17 (LwS gDF967 (UDF967.drop 4251) (LDF967.drop 4251) (ADF967.drop 4251) 4251 250 XDF967_16) := by
  unfold XDF967_17 XDF967_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_18 : Q.Le XDF967_18 (LwS gDF967 (UDF967.drop 4501) (LDF967.drop 4501) (ADF967.drop 4501) 4501 250 XDF967_17) := by
  unfold XDF967_18 XDF967_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_19 : Q.Le XDF967_19 (LwS gDF967 (UDF967.drop 4751) (LDF967.drop 4751) (ADF967.drop 4751) 4751 250 XDF967_18) := by
  unfold XDF967_19 XDF967_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF967_20 : Q.Le XDF967_20 (LwS gDF967 (UDF967.drop 5001) (LDF967.drop 5001) (ADF967.drop 5001) 5001 24 XDF967_19) := by
  unfold XDF967_20 XDF967_19; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
