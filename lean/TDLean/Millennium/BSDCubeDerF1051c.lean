/-
  TDLean.Millennium.BSDCubeDerF1051c -- kernel checks `lwFDF1051_5` … `lwFDF1051_15` of `BSDCubeDerF1051` (generated; see `BSDCubeDerF1051`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1051a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1051_5 : Q.Le XDF1051_5 (LwS gDF1051 (UDF1051.drop 1251) (LDF1051.drop 1251) (ADF1051.drop 1251) 1251 250 XDF1051_4) := by
  unfold XDF1051_5 XDF1051_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_6 : Q.Le XDF1051_6 (LwS gDF1051 (UDF1051.drop 1501) (LDF1051.drop 1501) (ADF1051.drop 1501) 1501 250 XDF1051_5) := by
  unfold XDF1051_6 XDF1051_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_7 : Q.Le XDF1051_7 (LwS gDF1051 (UDF1051.drop 1751) (LDF1051.drop 1751) (ADF1051.drop 1751) 1751 250 XDF1051_6) := by
  unfold XDF1051_7 XDF1051_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_8 : Q.Le XDF1051_8 (LwS gDF1051 (UDF1051.drop 2001) (LDF1051.drop 2001) (ADF1051.drop 2001) 2001 250 XDF1051_7) := by
  unfold XDF1051_8 XDF1051_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_9 : Q.Le XDF1051_9 (LwS gDF1051 (UDF1051.drop 2251) (LDF1051.drop 2251) (ADF1051.drop 2251) 2251 250 XDF1051_8) := by
  unfold XDF1051_9 XDF1051_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_10 : Q.Le XDF1051_10 (LwS gDF1051 (UDF1051.drop 2501) (LDF1051.drop 2501) (ADF1051.drop 2501) 2501 250 XDF1051_9) := by
  unfold XDF1051_10 XDF1051_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_11 : Q.Le XDF1051_11 (LwS gDF1051 (UDF1051.drop 2751) (LDF1051.drop 2751) (ADF1051.drop 2751) 2751 250 XDF1051_10) := by
  unfold XDF1051_11 XDF1051_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_12 : Q.Le XDF1051_12 (LwS gDF1051 (UDF1051.drop 3001) (LDF1051.drop 3001) (ADF1051.drop 3001) 3001 250 XDF1051_11) := by
  unfold XDF1051_12 XDF1051_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_13 : Q.Le XDF1051_13 (LwS gDF1051 (UDF1051.drop 3251) (LDF1051.drop 3251) (ADF1051.drop 3251) 3251 250 XDF1051_12) := by
  unfold XDF1051_13 XDF1051_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_14 : Q.Le XDF1051_14 (LwS gDF1051 (UDF1051.drop 3501) (LDF1051.drop 3501) (ADF1051.drop 3501) 3501 250 XDF1051_13) := by
  unfold XDF1051_14 XDF1051_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1051_15 : Q.Le XDF1051_15 (LwS gDF1051 (UDF1051.drop 3751) (LDF1051.drop 3751) (ADF1051.drop 3751) 3751 33 XDF1051_14) := by
  unfold XDF1051_15 XDF1051_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
