/-
  TDLean.Millennium.BSDCubeDerF1493c -- kernel checks `lwFDF1493_3` … `lwFDF1493_19` of `BSDCubeDerF1493` (generated; see `BSDCubeDerF1493`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1493a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1493_3 : Q.Le XDF1493_3 (LwS gDF1493 (UDF1493.drop 751) (LDF1493.drop 751) (ADF1493.drop 751) 751 250 XDF1493_2) := by
  unfold XDF1493_3 XDF1493_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_4 : Q.Le XDF1493_4 (LwS gDF1493 (UDF1493.drop 1001) (LDF1493.drop 1001) (ADF1493.drop 1001) 1001 250 XDF1493_3) := by
  unfold XDF1493_4 XDF1493_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_5 : Q.Le XDF1493_5 (LwS gDF1493 (UDF1493.drop 1251) (LDF1493.drop 1251) (ADF1493.drop 1251) 1251 250 XDF1493_4) := by
  unfold XDF1493_5 XDF1493_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_6 : Q.Le XDF1493_6 (LwS gDF1493 (UDF1493.drop 1501) (LDF1493.drop 1501) (ADF1493.drop 1501) 1501 250 XDF1493_5) := by
  unfold XDF1493_6 XDF1493_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_7 : Q.Le XDF1493_7 (LwS gDF1493 (UDF1493.drop 1751) (LDF1493.drop 1751) (ADF1493.drop 1751) 1751 250 XDF1493_6) := by
  unfold XDF1493_7 XDF1493_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_8 : Q.Le XDF1493_8 (LwS gDF1493 (UDF1493.drop 2001) (LDF1493.drop 2001) (ADF1493.drop 2001) 2001 250 XDF1493_7) := by
  unfold XDF1493_8 XDF1493_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_9 : Q.Le XDF1493_9 (LwS gDF1493 (UDF1493.drop 2251) (LDF1493.drop 2251) (ADF1493.drop 2251) 2251 250 XDF1493_8) := by
  unfold XDF1493_9 XDF1493_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_10 : Q.Le XDF1493_10 (LwS gDF1493 (UDF1493.drop 2501) (LDF1493.drop 2501) (ADF1493.drop 2501) 2501 250 XDF1493_9) := by
  unfold XDF1493_10 XDF1493_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_11 : Q.Le XDF1493_11 (LwS gDF1493 (UDF1493.drop 2751) (LDF1493.drop 2751) (ADF1493.drop 2751) 2751 250 XDF1493_10) := by
  unfold XDF1493_11 XDF1493_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_12 : Q.Le XDF1493_12 (LwS gDF1493 (UDF1493.drop 3001) (LDF1493.drop 3001) (ADF1493.drop 3001) 3001 250 XDF1493_11) := by
  unfold XDF1493_12 XDF1493_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_13 : Q.Le XDF1493_13 (LwS gDF1493 (UDF1493.drop 3251) (LDF1493.drop 3251) (ADF1493.drop 3251) 3251 250 XDF1493_12) := by
  unfold XDF1493_13 XDF1493_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_14 : Q.Le XDF1493_14 (LwS gDF1493 (UDF1493.drop 3501) (LDF1493.drop 3501) (ADF1493.drop 3501) 3501 250 XDF1493_13) := by
  unfold XDF1493_14 XDF1493_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_15 : Q.Le XDF1493_15 (LwS gDF1493 (UDF1493.drop 3751) (LDF1493.drop 3751) (ADF1493.drop 3751) 3751 250 XDF1493_14) := by
  unfold XDF1493_15 XDF1493_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_16 : Q.Le XDF1493_16 (LwS gDF1493 (UDF1493.drop 4001) (LDF1493.drop 4001) (ADF1493.drop 4001) 4001 250 XDF1493_15) := by
  unfold XDF1493_16 XDF1493_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_17 : Q.Le XDF1493_17 (LwS gDF1493 (UDF1493.drop 4251) (LDF1493.drop 4251) (ADF1493.drop 4251) 4251 250 XDF1493_16) := by
  unfold XDF1493_17 XDF1493_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_18 : Q.Le XDF1493_18 (LwS gDF1493 (UDF1493.drop 4501) (LDF1493.drop 4501) (ADF1493.drop 4501) 4501 250 XDF1493_17) := by
  unfold XDF1493_18 XDF1493_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_19 : Q.Le XDF1493_19 (LwS gDF1493 (UDF1493.drop 4751) (LDF1493.drop 4751) (ADF1493.drop 4751) 4751 250 XDF1493_18) := by
  unfold XDF1493_19 XDF1493_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
