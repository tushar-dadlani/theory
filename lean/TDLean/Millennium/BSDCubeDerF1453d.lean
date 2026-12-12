/-
  TDLean.Millennium.BSDCubeDerF1453d -- kernel checks `lwFDF1453_16` … `lwFDF1453_30` of `BSDCubeDerF1453` (generated; see `BSDCubeDerF1453`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1453a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1453_16 : Q.Le XDF1453_16 (LwS gDF1453 (UDF1453.drop 4001) (LDF1453.drop 4001) (ADF1453.drop 4001) 4001 250 XDF1453_15) := by
  unfold XDF1453_16 XDF1453_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_17 : Q.Le XDF1453_17 (LwS gDF1453 (UDF1453.drop 4251) (LDF1453.drop 4251) (ADF1453.drop 4251) 4251 250 XDF1453_16) := by
  unfold XDF1453_17 XDF1453_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_18 : Q.Le XDF1453_18 (LwS gDF1453 (UDF1453.drop 4501) (LDF1453.drop 4501) (ADF1453.drop 4501) 4501 250 XDF1453_17) := by
  unfold XDF1453_18 XDF1453_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_19 : Q.Le XDF1453_19 (LwS gDF1453 (UDF1453.drop 4751) (LDF1453.drop 4751) (ADF1453.drop 4751) 4751 250 XDF1453_18) := by
  unfold XDF1453_19 XDF1453_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_20 : Q.Le XDF1453_20 (LwS gDF1453 (UDF1453.drop 5001) (LDF1453.drop 5001) (ADF1453.drop 5001) 5001 250 XDF1453_19) := by
  unfold XDF1453_20 XDF1453_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_21 : Q.Le XDF1453_21 (LwS gDF1453 (UDF1453.drop 5251) (LDF1453.drop 5251) (ADF1453.drop 5251) 5251 250 XDF1453_20) := by
  unfold XDF1453_21 XDF1453_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_22 : Q.Le XDF1453_22 (LwS gDF1453 (UDF1453.drop 5501) (LDF1453.drop 5501) (ADF1453.drop 5501) 5501 250 XDF1453_21) := by
  unfold XDF1453_22 XDF1453_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_23 : Q.Le XDF1453_23 (LwS gDF1453 (UDF1453.drop 5751) (LDF1453.drop 5751) (ADF1453.drop 5751) 5751 250 XDF1453_22) := by
  unfold XDF1453_23 XDF1453_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_24 : Q.Le XDF1453_24 (LwS gDF1453 (UDF1453.drop 6001) (LDF1453.drop 6001) (ADF1453.drop 6001) 6001 250 XDF1453_23) := by
  unfold XDF1453_24 XDF1453_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_25 : Q.Le XDF1453_25 (LwS gDF1453 (UDF1453.drop 6251) (LDF1453.drop 6251) (ADF1453.drop 6251) 6251 250 XDF1453_24) := by
  unfold XDF1453_25 XDF1453_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_26 : Q.Le XDF1453_26 (LwS gDF1453 (UDF1453.drop 6501) (LDF1453.drop 6501) (ADF1453.drop 6501) 6501 250 XDF1453_25) := by
  unfold XDF1453_26 XDF1453_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_27 : Q.Le XDF1453_27 (LwS gDF1453 (UDF1453.drop 6751) (LDF1453.drop 6751) (ADF1453.drop 6751) 6751 250 XDF1453_26) := by
  unfold XDF1453_27 XDF1453_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_28 : Q.Le XDF1453_28 (LwS gDF1453 (UDF1453.drop 7001) (LDF1453.drop 7001) (ADF1453.drop 7001) 7001 250 XDF1453_27) := by
  unfold XDF1453_28 XDF1453_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_29 : Q.Le XDF1453_29 (LwS gDF1453 (UDF1453.drop 7251) (LDF1453.drop 7251) (ADF1453.drop 7251) 7251 250 XDF1453_28) := by
  unfold XDF1453_29 XDF1453_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_30 : Q.Le XDF1453_30 (LwS gDF1453 (UDF1453.drop 7501) (LDF1453.drop 7501) (ADF1453.drop 7501) 7501 50 XDF1453_29) := by
  unfold XDF1453_30 XDF1453_29; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
