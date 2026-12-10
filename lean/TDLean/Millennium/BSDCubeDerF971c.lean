/-
  TDLean.Millennium.BSDCubeDerF971c -- kernel checks `lwFDF971_7` … `lwFDF971_22` of `BSDCubeDerF971` (generated; see `BSDCubeDerF971`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF971a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF971_7 : Q.Le XDF971_7 (LwS gDF971 (UDF971.drop 1751) (LDF971.drop 1751) (ADF971.drop 1751) 1751 250 XDF971_6) := by
  unfold XDF971_7 XDF971_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_8 : Q.Le XDF971_8 (LwS gDF971 (UDF971.drop 2001) (LDF971.drop 2001) (ADF971.drop 2001) 2001 250 XDF971_7) := by
  unfold XDF971_8 XDF971_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_9 : Q.Le XDF971_9 (LwS gDF971 (UDF971.drop 2251) (LDF971.drop 2251) (ADF971.drop 2251) 2251 250 XDF971_8) := by
  unfold XDF971_9 XDF971_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_10 : Q.Le XDF971_10 (LwS gDF971 (UDF971.drop 2501) (LDF971.drop 2501) (ADF971.drop 2501) 2501 250 XDF971_9) := by
  unfold XDF971_10 XDF971_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_11 : Q.Le XDF971_11 (LwS gDF971 (UDF971.drop 2751) (LDF971.drop 2751) (ADF971.drop 2751) 2751 250 XDF971_10) := by
  unfold XDF971_11 XDF971_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_12 : Q.Le XDF971_12 (LwS gDF971 (UDF971.drop 3001) (LDF971.drop 3001) (ADF971.drop 3001) 3001 250 XDF971_11) := by
  unfold XDF971_12 XDF971_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_13 : Q.Le XDF971_13 (LwS gDF971 (UDF971.drop 3251) (LDF971.drop 3251) (ADF971.drop 3251) 3251 250 XDF971_12) := by
  unfold XDF971_13 XDF971_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_14 : Q.Le XDF971_14 (LwS gDF971 (UDF971.drop 3501) (LDF971.drop 3501) (ADF971.drop 3501) 3501 250 XDF971_13) := by
  unfold XDF971_14 XDF971_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_15 : Q.Le XDF971_15 (LwS gDF971 (UDF971.drop 3751) (LDF971.drop 3751) (ADF971.drop 3751) 3751 250 XDF971_14) := by
  unfold XDF971_15 XDF971_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_16 : Q.Le XDF971_16 (LwS gDF971 (UDF971.drop 4001) (LDF971.drop 4001) (ADF971.drop 4001) 4001 250 XDF971_15) := by
  unfold XDF971_16 XDF971_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_17 : Q.Le XDF971_17 (LwS gDF971 (UDF971.drop 4251) (LDF971.drop 4251) (ADF971.drop 4251) 4251 250 XDF971_16) := by
  unfold XDF971_17 XDF971_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_18 : Q.Le XDF971_18 (LwS gDF971 (UDF971.drop 4501) (LDF971.drop 4501) (ADF971.drop 4501) 4501 250 XDF971_17) := by
  unfold XDF971_18 XDF971_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_19 : Q.Le XDF971_19 (LwS gDF971 (UDF971.drop 4751) (LDF971.drop 4751) (ADF971.drop 4751) 4751 250 XDF971_18) := by
  unfold XDF971_19 XDF971_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_20 : Q.Le XDF971_20 (LwS gDF971 (UDF971.drop 5001) (LDF971.drop 5001) (ADF971.drop 5001) 5001 250 XDF971_19) := by
  unfold XDF971_20 XDF971_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_21 : Q.Le XDF971_21 (LwS gDF971 (UDF971.drop 5251) (LDF971.drop 5251) (ADF971.drop 5251) 5251 250 XDF971_20) := by
  unfold XDF971_21 XDF971_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF971_22 : Q.Le XDF971_22 (LwS gDF971 (UDF971.drop 5501) (LDF971.drop 5501) (ADF971.drop 5501) 5501 50 XDF971_21) := by
  unfold XDF971_22 XDF971_21; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
