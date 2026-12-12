/-
  TDLean.Millennium.BSDCubeDerF1489e -- kernel checks `lwFDF1489_14` … `lwFDF1489_23` of `BSDCubeDerF1489` (generated; see `BSDCubeDerF1489`).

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
theorem lwFDF1489_14 : Q.Le XDF1489_14 (LwS gDF1489 (UDF1489.drop 3501) (LDF1489.drop 3501) (ADF1489.drop 3501) 3501 250 XDF1489_13) := by
  unfold XDF1489_14 XDF1489_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_15 : Q.Le XDF1489_15 (LwS gDF1489 (UDF1489.drop 3751) (LDF1489.drop 3751) (ADF1489.drop 3751) 3751 250 XDF1489_14) := by
  unfold XDF1489_15 XDF1489_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_16 : Q.Le XDF1489_16 (LwS gDF1489 (UDF1489.drop 4001) (LDF1489.drop 4001) (ADF1489.drop 4001) 4001 250 XDF1489_15) := by
  unfold XDF1489_16 XDF1489_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_17 : Q.Le XDF1489_17 (LwS gDF1489 (UDF1489.drop 4251) (LDF1489.drop 4251) (ADF1489.drop 4251) 4251 250 XDF1489_16) := by
  unfold XDF1489_17 XDF1489_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_18 : Q.Le XDF1489_18 (LwS gDF1489 (UDF1489.drop 4501) (LDF1489.drop 4501) (ADF1489.drop 4501) 4501 250 XDF1489_17) := by
  unfold XDF1489_18 XDF1489_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_19 : Q.Le XDF1489_19 (LwS gDF1489 (UDF1489.drop 4751) (LDF1489.drop 4751) (ADF1489.drop 4751) 4751 250 XDF1489_18) := by
  unfold XDF1489_19 XDF1489_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_20 : Q.Le XDF1489_20 (LwS gDF1489 (UDF1489.drop 5001) (LDF1489.drop 5001) (ADF1489.drop 5001) 5001 250 XDF1489_19) := by
  unfold XDF1489_20 XDF1489_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_21 : Q.Le XDF1489_21 (LwS gDF1489 (UDF1489.drop 5251) (LDF1489.drop 5251) (ADF1489.drop 5251) 5251 250 XDF1489_20) := by
  unfold XDF1489_21 XDF1489_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_22 : Q.Le XDF1489_22 (LwS gDF1489 (UDF1489.drop 5501) (LDF1489.drop 5501) (ADF1489.drop 5501) 5501 250 XDF1489_21) := by
  unfold XDF1489_22 XDF1489_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_23 : Q.Le XDF1489_23 (LwS gDF1489 (UDF1489.drop 5751) (LDF1489.drop 5751) (ADF1489.drop 5751) 5751 250 XDF1489_22) := by
  unfold XDF1489_23 XDF1489_22; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
