/-
  TDLean.Millennium.BSDCubeDerF733c -- kernel checks `lwFDF733_5` … `lwFDF733_15` of `BSDCubeDerF733` (generated; see `BSDCubeDerF733`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF733a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF733_5 : Q.Le XDF733_5 (LwS gDF733 (UDF733.drop 1251) (LDF733.drop 1251) (ADF733.drop 1251) 1251 250 XDF733_4) := by
  unfold XDF733_5 XDF733_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_6 : Q.Le XDF733_6 (LwS gDF733 (UDF733.drop 1501) (LDF733.drop 1501) (ADF733.drop 1501) 1501 250 XDF733_5) := by
  unfold XDF733_6 XDF733_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_7 : Q.Le XDF733_7 (LwS gDF733 (UDF733.drop 1751) (LDF733.drop 1751) (ADF733.drop 1751) 1751 250 XDF733_6) := by
  unfold XDF733_7 XDF733_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_8 : Q.Le XDF733_8 (LwS gDF733 (UDF733.drop 2001) (LDF733.drop 2001) (ADF733.drop 2001) 2001 250 XDF733_7) := by
  unfold XDF733_8 XDF733_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_9 : Q.Le XDF733_9 (LwS gDF733 (UDF733.drop 2251) (LDF733.drop 2251) (ADF733.drop 2251) 2251 250 XDF733_8) := by
  unfold XDF733_9 XDF733_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_10 : Q.Le XDF733_10 (LwS gDF733 (UDF733.drop 2501) (LDF733.drop 2501) (ADF733.drop 2501) 2501 250 XDF733_9) := by
  unfold XDF733_10 XDF733_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_11 : Q.Le XDF733_11 (LwS gDF733 (UDF733.drop 2751) (LDF733.drop 2751) (ADF733.drop 2751) 2751 250 XDF733_10) := by
  unfold XDF733_11 XDF733_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_12 : Q.Le XDF733_12 (LwS gDF733 (UDF733.drop 3001) (LDF733.drop 3001) (ADF733.drop 3001) 3001 250 XDF733_11) := by
  unfold XDF733_12 XDF733_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_13 : Q.Le XDF733_13 (LwS gDF733 (UDF733.drop 3251) (LDF733.drop 3251) (ADF733.drop 3251) 3251 250 XDF733_12) := by
  unfold XDF733_13 XDF733_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_14 : Q.Le XDF733_14 (LwS gDF733 (UDF733.drop 3501) (LDF733.drop 3501) (ADF733.drop 3501) 3501 250 XDF733_13) := by
  unfold XDF733_14 XDF733_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_15 : Q.Le XDF733_15 (LwS gDF733 (UDF733.drop 3751) (LDF733.drop 3751) (ADF733.drop 3751) 3751 58 XDF733_14) := by
  unfold XDF733_15 XDF733_14; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
