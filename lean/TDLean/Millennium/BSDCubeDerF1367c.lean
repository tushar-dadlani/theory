/-
  TDLean.Millennium.BSDCubeDerF1367c -- kernel checks `lwFDF1367_3` … `lwFDF1367_18` of `BSDCubeDerF1367` (generated; see `BSDCubeDerF1367`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1367a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1367_3 : Q.Le XDF1367_3 (LwS gDF1367 (UDF1367.drop 751) (LDF1367.drop 751) (ADF1367.drop 751) 751 250 XDF1367_2) := by
  unfold XDF1367_3 XDF1367_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_4 : Q.Le XDF1367_4 (LwS gDF1367 (UDF1367.drop 1001) (LDF1367.drop 1001) (ADF1367.drop 1001) 1001 250 XDF1367_3) := by
  unfold XDF1367_4 XDF1367_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_5 : Q.Le XDF1367_5 (LwS gDF1367 (UDF1367.drop 1251) (LDF1367.drop 1251) (ADF1367.drop 1251) 1251 250 XDF1367_4) := by
  unfold XDF1367_5 XDF1367_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_6 : Q.Le XDF1367_6 (LwS gDF1367 (UDF1367.drop 1501) (LDF1367.drop 1501) (ADF1367.drop 1501) 1501 250 XDF1367_5) := by
  unfold XDF1367_6 XDF1367_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_7 : Q.Le XDF1367_7 (LwS gDF1367 (UDF1367.drop 1751) (LDF1367.drop 1751) (ADF1367.drop 1751) 1751 250 XDF1367_6) := by
  unfold XDF1367_7 XDF1367_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_8 : Q.Le XDF1367_8 (LwS gDF1367 (UDF1367.drop 2001) (LDF1367.drop 2001) (ADF1367.drop 2001) 2001 250 XDF1367_7) := by
  unfold XDF1367_8 XDF1367_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_9 : Q.Le XDF1367_9 (LwS gDF1367 (UDF1367.drop 2251) (LDF1367.drop 2251) (ADF1367.drop 2251) 2251 250 XDF1367_8) := by
  unfold XDF1367_9 XDF1367_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_10 : Q.Le XDF1367_10 (LwS gDF1367 (UDF1367.drop 2501) (LDF1367.drop 2501) (ADF1367.drop 2501) 2501 250 XDF1367_9) := by
  unfold XDF1367_10 XDF1367_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_11 : Q.Le XDF1367_11 (LwS gDF1367 (UDF1367.drop 2751) (LDF1367.drop 2751) (ADF1367.drop 2751) 2751 250 XDF1367_10) := by
  unfold XDF1367_11 XDF1367_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_12 : Q.Le XDF1367_12 (LwS gDF1367 (UDF1367.drop 3001) (LDF1367.drop 3001) (ADF1367.drop 3001) 3001 250 XDF1367_11) := by
  unfold XDF1367_12 XDF1367_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_13 : Q.Le XDF1367_13 (LwS gDF1367 (UDF1367.drop 3251) (LDF1367.drop 3251) (ADF1367.drop 3251) 3251 250 XDF1367_12) := by
  unfold XDF1367_13 XDF1367_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_14 : Q.Le XDF1367_14 (LwS gDF1367 (UDF1367.drop 3501) (LDF1367.drop 3501) (ADF1367.drop 3501) 3501 250 XDF1367_13) := by
  unfold XDF1367_14 XDF1367_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_15 : Q.Le XDF1367_15 (LwS gDF1367 (UDF1367.drop 3751) (LDF1367.drop 3751) (ADF1367.drop 3751) 3751 250 XDF1367_14) := by
  unfold XDF1367_15 XDF1367_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_16 : Q.Le XDF1367_16 (LwS gDF1367 (UDF1367.drop 4001) (LDF1367.drop 4001) (ADF1367.drop 4001) 4001 250 XDF1367_15) := by
  unfold XDF1367_16 XDF1367_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_17 : Q.Le XDF1367_17 (LwS gDF1367 (UDF1367.drop 4251) (LDF1367.drop 4251) (ADF1367.drop 4251) 4251 250 XDF1367_16) := by
  unfold XDF1367_17 XDF1367_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_18 : Q.Le XDF1367_18 (LwS gDF1367 (UDF1367.drop 4501) (LDF1367.drop 4501) (ADF1367.drop 4501) 4501 250 XDF1367_17) := by
  unfold XDF1367_18 XDF1367_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
