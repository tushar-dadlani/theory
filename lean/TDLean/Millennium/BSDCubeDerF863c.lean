/-
  TDLean.Millennium.BSDCubeDerF863c -- kernel checks `lwFDF863_7` … `lwFDF863_21` of `BSDCubeDerF863` (generated; see `BSDCubeDerF863`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF863a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF863_7 : Q.Le XDF863_7 (LwS gDF863 (UDF863.drop 1751) (LDF863.drop 1751) (ADF863.drop 1751) 1751 250 XDF863_6) := by
  unfold XDF863_7 XDF863_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_8 : Q.Le XDF863_8 (LwS gDF863 (UDF863.drop 2001) (LDF863.drop 2001) (ADF863.drop 2001) 2001 250 XDF863_7) := by
  unfold XDF863_8 XDF863_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_9 : Q.Le XDF863_9 (LwS gDF863 (UDF863.drop 2251) (LDF863.drop 2251) (ADF863.drop 2251) 2251 250 XDF863_8) := by
  unfold XDF863_9 XDF863_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_10 : Q.Le XDF863_10 (LwS gDF863 (UDF863.drop 2501) (LDF863.drop 2501) (ADF863.drop 2501) 2501 250 XDF863_9) := by
  unfold XDF863_10 XDF863_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_11 : Q.Le XDF863_11 (LwS gDF863 (UDF863.drop 2751) (LDF863.drop 2751) (ADF863.drop 2751) 2751 250 XDF863_10) := by
  unfold XDF863_11 XDF863_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_12 : Q.Le XDF863_12 (LwS gDF863 (UDF863.drop 3001) (LDF863.drop 3001) (ADF863.drop 3001) 3001 250 XDF863_11) := by
  unfold XDF863_12 XDF863_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_13 : Q.Le XDF863_13 (LwS gDF863 (UDF863.drop 3251) (LDF863.drop 3251) (ADF863.drop 3251) 3251 250 XDF863_12) := by
  unfold XDF863_13 XDF863_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_14 : Q.Le XDF863_14 (LwS gDF863 (UDF863.drop 3501) (LDF863.drop 3501) (ADF863.drop 3501) 3501 250 XDF863_13) := by
  unfold XDF863_14 XDF863_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_15 : Q.Le XDF863_15 (LwS gDF863 (UDF863.drop 3751) (LDF863.drop 3751) (ADF863.drop 3751) 3751 250 XDF863_14) := by
  unfold XDF863_15 XDF863_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_16 : Q.Le XDF863_16 (LwS gDF863 (UDF863.drop 4001) (LDF863.drop 4001) (ADF863.drop 4001) 4001 250 XDF863_15) := by
  unfold XDF863_16 XDF863_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_17 : Q.Le XDF863_17 (LwS gDF863 (UDF863.drop 4251) (LDF863.drop 4251) (ADF863.drop 4251) 4251 250 XDF863_16) := by
  unfold XDF863_17 XDF863_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_18 : Q.Le XDF863_18 (LwS gDF863 (UDF863.drop 4501) (LDF863.drop 4501) (ADF863.drop 4501) 4501 250 XDF863_17) := by
  unfold XDF863_18 XDF863_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_19 : Q.Le XDF863_19 (LwS gDF863 (UDF863.drop 4751) (LDF863.drop 4751) (ADF863.drop 4751) 4751 250 XDF863_18) := by
  unfold XDF863_19 XDF863_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_20 : Q.Le XDF863_20 (LwS gDF863 (UDF863.drop 5001) (LDF863.drop 5001) (ADF863.drop 5001) 5001 250 XDF863_19) := by
  unfold XDF863_20 XDF863_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF863_21 : Q.Le XDF863_21 (LwS gDF863 (UDF863.drop 5251) (LDF863.drop 5251) (ADF863.drop 5251) 5251 131 XDF863_20) := by
  unfold XDF863_21 XDF863_20; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
