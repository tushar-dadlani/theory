/-
  TDLean.Millennium.BSDCubeDerF1223c -- kernel checks `lwFDF1223_3` … `lwFDF1223_17` of `BSDCubeDerF1223` (generated; see `BSDCubeDerF1223`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1223a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1223_3 : Q.Le XDF1223_3 (LwS gDF1223 (UDF1223.drop 751) (LDF1223.drop 751) (ADF1223.drop 751) 751 250 XDF1223_2) := by
  unfold XDF1223_3 XDF1223_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_4 : Q.Le XDF1223_4 (LwS gDF1223 (UDF1223.drop 1001) (LDF1223.drop 1001) (ADF1223.drop 1001) 1001 250 XDF1223_3) := by
  unfold XDF1223_4 XDF1223_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_5 : Q.Le XDF1223_5 (LwS gDF1223 (UDF1223.drop 1251) (LDF1223.drop 1251) (ADF1223.drop 1251) 1251 250 XDF1223_4) := by
  unfold XDF1223_5 XDF1223_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_6 : Q.Le XDF1223_6 (LwS gDF1223 (UDF1223.drop 1501) (LDF1223.drop 1501) (ADF1223.drop 1501) 1501 250 XDF1223_5) := by
  unfold XDF1223_6 XDF1223_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_7 : Q.Le XDF1223_7 (LwS gDF1223 (UDF1223.drop 1751) (LDF1223.drop 1751) (ADF1223.drop 1751) 1751 250 XDF1223_6) := by
  unfold XDF1223_7 XDF1223_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_8 : Q.Le XDF1223_8 (LwS gDF1223 (UDF1223.drop 2001) (LDF1223.drop 2001) (ADF1223.drop 2001) 2001 250 XDF1223_7) := by
  unfold XDF1223_8 XDF1223_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_9 : Q.Le XDF1223_9 (LwS gDF1223 (UDF1223.drop 2251) (LDF1223.drop 2251) (ADF1223.drop 2251) 2251 250 XDF1223_8) := by
  unfold XDF1223_9 XDF1223_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_10 : Q.Le XDF1223_10 (LwS gDF1223 (UDF1223.drop 2501) (LDF1223.drop 2501) (ADF1223.drop 2501) 2501 250 XDF1223_9) := by
  unfold XDF1223_10 XDF1223_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_11 : Q.Le XDF1223_11 (LwS gDF1223 (UDF1223.drop 2751) (LDF1223.drop 2751) (ADF1223.drop 2751) 2751 250 XDF1223_10) := by
  unfold XDF1223_11 XDF1223_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_12 : Q.Le XDF1223_12 (LwS gDF1223 (UDF1223.drop 3001) (LDF1223.drop 3001) (ADF1223.drop 3001) 3001 250 XDF1223_11) := by
  unfold XDF1223_12 XDF1223_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_13 : Q.Le XDF1223_13 (LwS gDF1223 (UDF1223.drop 3251) (LDF1223.drop 3251) (ADF1223.drop 3251) 3251 250 XDF1223_12) := by
  unfold XDF1223_13 XDF1223_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_14 : Q.Le XDF1223_14 (LwS gDF1223 (UDF1223.drop 3501) (LDF1223.drop 3501) (ADF1223.drop 3501) 3501 250 XDF1223_13) := by
  unfold XDF1223_14 XDF1223_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_15 : Q.Le XDF1223_15 (LwS gDF1223 (UDF1223.drop 3751) (LDF1223.drop 3751) (ADF1223.drop 3751) 3751 250 XDF1223_14) := by
  unfold XDF1223_15 XDF1223_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_16 : Q.Le XDF1223_16 (LwS gDF1223 (UDF1223.drop 4001) (LDF1223.drop 4001) (ADF1223.drop 4001) 4001 250 XDF1223_15) := by
  unfold XDF1223_16 XDF1223_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_17 : Q.Le XDF1223_17 (LwS gDF1223 (UDF1223.drop 4251) (LDF1223.drop 4251) (ADF1223.drop 4251) 4251 250 XDF1223_16) := by
  unfold XDF1223_17 XDF1223_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
