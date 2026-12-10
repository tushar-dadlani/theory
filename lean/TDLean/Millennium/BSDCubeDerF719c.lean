/-
  TDLean.Millennium.BSDCubeDerF719c -- kernel checks `lwFDF719_5` … `lwFDF719_17` of `BSDCubeDerF719` (generated; see `BSDCubeDerF719`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF719a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF719_5 : Q.Le XDF719_5 (LwS gDF719 (UDF719.drop 1251) (LDF719.drop 1251) (ADF719.drop 1251) 1251 250 XDF719_4) := by
  unfold XDF719_5 XDF719_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_6 : Q.Le XDF719_6 (LwS gDF719 (UDF719.drop 1501) (LDF719.drop 1501) (ADF719.drop 1501) 1501 250 XDF719_5) := by
  unfold XDF719_6 XDF719_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_7 : Q.Le XDF719_7 (LwS gDF719 (UDF719.drop 1751) (LDF719.drop 1751) (ADF719.drop 1751) 1751 250 XDF719_6) := by
  unfold XDF719_7 XDF719_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_8 : Q.Le XDF719_8 (LwS gDF719 (UDF719.drop 2001) (LDF719.drop 2001) (ADF719.drop 2001) 2001 250 XDF719_7) := by
  unfold XDF719_8 XDF719_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_9 : Q.Le XDF719_9 (LwS gDF719 (UDF719.drop 2251) (LDF719.drop 2251) (ADF719.drop 2251) 2251 250 XDF719_8) := by
  unfold XDF719_9 XDF719_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_10 : Q.Le XDF719_10 (LwS gDF719 (UDF719.drop 2501) (LDF719.drop 2501) (ADF719.drop 2501) 2501 250 XDF719_9) := by
  unfold XDF719_10 XDF719_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_11 : Q.Le XDF719_11 (LwS gDF719 (UDF719.drop 2751) (LDF719.drop 2751) (ADF719.drop 2751) 2751 250 XDF719_10) := by
  unfold XDF719_11 XDF719_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_12 : Q.Le XDF719_12 (LwS gDF719 (UDF719.drop 3001) (LDF719.drop 3001) (ADF719.drop 3001) 3001 250 XDF719_11) := by
  unfold XDF719_12 XDF719_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_13 : Q.Le XDF719_13 (LwS gDF719 (UDF719.drop 3251) (LDF719.drop 3251) (ADF719.drop 3251) 3251 250 XDF719_12) := by
  unfold XDF719_13 XDF719_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_14 : Q.Le XDF719_14 (LwS gDF719 (UDF719.drop 3501) (LDF719.drop 3501) (ADF719.drop 3501) 3501 250 XDF719_13) := by
  unfold XDF719_14 XDF719_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_15 : Q.Le XDF719_15 (LwS gDF719 (UDF719.drop 3751) (LDF719.drop 3751) (ADF719.drop 3751) 3751 250 XDF719_14) := by
  unfold XDF719_15 XDF719_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_16 : Q.Le XDF719_16 (LwS gDF719 (UDF719.drop 4001) (LDF719.drop 4001) (ADF719.drop 4001) 4001 250 XDF719_15) := by
  unfold XDF719_16 XDF719_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF719_17 : Q.Le XDF719_17 (LwS gDF719 (UDF719.drop 4251) (LDF719.drop 4251) (ADF719.drop 4251) 4251 233 XDF719_16) := by
  unfold XDF719_17 XDF719_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
