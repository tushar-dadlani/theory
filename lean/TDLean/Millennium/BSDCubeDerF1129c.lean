/-
  TDLean.Millennium.BSDCubeDerF1129c -- kernel checks `lwFDF1129_2` … `lwFDF1129_16` of `BSDCubeDerF1129` (generated; see `BSDCubeDerF1129`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1129a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1129_2 : Q.Le XDF1129_2 (LwS gDF1129 (UDF1129.drop 501) (LDF1129.drop 501) (ADF1129.drop 501) 501 250 XDF1129_1) := by
  unfold XDF1129_2 XDF1129_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_3 : Q.Le XDF1129_3 (LwS gDF1129 (UDF1129.drop 751) (LDF1129.drop 751) (ADF1129.drop 751) 751 250 XDF1129_2) := by
  unfold XDF1129_3 XDF1129_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_4 : Q.Le XDF1129_4 (LwS gDF1129 (UDF1129.drop 1001) (LDF1129.drop 1001) (ADF1129.drop 1001) 1001 250 XDF1129_3) := by
  unfold XDF1129_4 XDF1129_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_5 : Q.Le XDF1129_5 (LwS gDF1129 (UDF1129.drop 1251) (LDF1129.drop 1251) (ADF1129.drop 1251) 1251 250 XDF1129_4) := by
  unfold XDF1129_5 XDF1129_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_6 : Q.Le XDF1129_6 (LwS gDF1129 (UDF1129.drop 1501) (LDF1129.drop 1501) (ADF1129.drop 1501) 1501 250 XDF1129_5) := by
  unfold XDF1129_6 XDF1129_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_7 : Q.Le XDF1129_7 (LwS gDF1129 (UDF1129.drop 1751) (LDF1129.drop 1751) (ADF1129.drop 1751) 1751 250 XDF1129_6) := by
  unfold XDF1129_7 XDF1129_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_8 : Q.Le XDF1129_8 (LwS gDF1129 (UDF1129.drop 2001) (LDF1129.drop 2001) (ADF1129.drop 2001) 2001 250 XDF1129_7) := by
  unfold XDF1129_8 XDF1129_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_9 : Q.Le XDF1129_9 (LwS gDF1129 (UDF1129.drop 2251) (LDF1129.drop 2251) (ADF1129.drop 2251) 2251 250 XDF1129_8) := by
  unfold XDF1129_9 XDF1129_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_10 : Q.Le XDF1129_10 (LwS gDF1129 (UDF1129.drop 2501) (LDF1129.drop 2501) (ADF1129.drop 2501) 2501 250 XDF1129_9) := by
  unfold XDF1129_10 XDF1129_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_11 : Q.Le XDF1129_11 (LwS gDF1129 (UDF1129.drop 2751) (LDF1129.drop 2751) (ADF1129.drop 2751) 2751 250 XDF1129_10) := by
  unfold XDF1129_11 XDF1129_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_12 : Q.Le XDF1129_12 (LwS gDF1129 (UDF1129.drop 3001) (LDF1129.drop 3001) (ADF1129.drop 3001) 3001 250 XDF1129_11) := by
  unfold XDF1129_12 XDF1129_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_13 : Q.Le XDF1129_13 (LwS gDF1129 (UDF1129.drop 3251) (LDF1129.drop 3251) (ADF1129.drop 3251) 3251 250 XDF1129_12) := by
  unfold XDF1129_13 XDF1129_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_14 : Q.Le XDF1129_14 (LwS gDF1129 (UDF1129.drop 3501) (LDF1129.drop 3501) (ADF1129.drop 3501) 3501 250 XDF1129_13) := by
  unfold XDF1129_14 XDF1129_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_15 : Q.Le XDF1129_15 (LwS gDF1129 (UDF1129.drop 3751) (LDF1129.drop 3751) (ADF1129.drop 3751) 3751 250 XDF1129_14) := by
  unfold XDF1129_15 XDF1129_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_16 : Q.Le XDF1129_16 (LwS gDF1129 (UDF1129.drop 4001) (LDF1129.drop 4001) (ADF1129.drop 4001) 4001 250 XDF1129_15) := by
  unfold XDF1129_16 XDF1129_15; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
