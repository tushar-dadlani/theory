/-
  TDLean.Millennium.BSDCubeDerF1489d -- kernel checks `lwFDF1489_4` … `lwFDF1489_13` of `BSDCubeDerF1489` (generated; see `BSDCubeDerF1489`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1489a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1489_4 : Q.Le XDF1489_4 (LwS gDF1489 (UDF1489.drop 1001) (LDF1489.drop 1001) (ADF1489.drop 1001) 1001 250 XDF1489_3) := by
  unfold XDF1489_4 XDF1489_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_5 : Q.Le XDF1489_5 (LwS gDF1489 (UDF1489.drop 1251) (LDF1489.drop 1251) (ADF1489.drop 1251) 1251 250 XDF1489_4) := by
  unfold XDF1489_5 XDF1489_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_6 : Q.Le XDF1489_6 (LwS gDF1489 (UDF1489.drop 1501) (LDF1489.drop 1501) (ADF1489.drop 1501) 1501 250 XDF1489_5) := by
  unfold XDF1489_6 XDF1489_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_7 : Q.Le XDF1489_7 (LwS gDF1489 (UDF1489.drop 1751) (LDF1489.drop 1751) (ADF1489.drop 1751) 1751 250 XDF1489_6) := by
  unfold XDF1489_7 XDF1489_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_8 : Q.Le XDF1489_8 (LwS gDF1489 (UDF1489.drop 2001) (LDF1489.drop 2001) (ADF1489.drop 2001) 2001 250 XDF1489_7) := by
  unfold XDF1489_8 XDF1489_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_9 : Q.Le XDF1489_9 (LwS gDF1489 (UDF1489.drop 2251) (LDF1489.drop 2251) (ADF1489.drop 2251) 2251 250 XDF1489_8) := by
  unfold XDF1489_9 XDF1489_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_10 : Q.Le XDF1489_10 (LwS gDF1489 (UDF1489.drop 2501) (LDF1489.drop 2501) (ADF1489.drop 2501) 2501 250 XDF1489_9) := by
  unfold XDF1489_10 XDF1489_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_11 : Q.Le XDF1489_11 (LwS gDF1489 (UDF1489.drop 2751) (LDF1489.drop 2751) (ADF1489.drop 2751) 2751 250 XDF1489_10) := by
  unfold XDF1489_11 XDF1489_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_12 : Q.Le XDF1489_12 (LwS gDF1489 (UDF1489.drop 3001) (LDF1489.drop 3001) (ADF1489.drop 3001) 3001 250 XDF1489_11) := by
  unfold XDF1489_12 XDF1489_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_13 : Q.Le XDF1489_13 (LwS gDF1489 (UDF1489.drop 3251) (LDF1489.drop 3251) (ADF1489.drop 3251) 3251 250 XDF1489_12) := by
  unfold XDF1489_13 XDF1489_12; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
