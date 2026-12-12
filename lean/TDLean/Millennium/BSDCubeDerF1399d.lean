/-
  TDLean.Millennium.BSDCubeDerF1399d -- kernel checks `lwFDF1399_16` … `lwFDF1399_31` of `BSDCubeDerF1399` (generated; see `BSDCubeDerF1399`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1399a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1399_16 : Q.Le XDF1399_16 (LwS gDF1399 (UDF1399.drop 4001) (LDF1399.drop 4001) (ADF1399.drop 4001) 4001 250 XDF1399_15) := by
  unfold XDF1399_16 XDF1399_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_17 : Q.Le XDF1399_17 (LwS gDF1399 (UDF1399.drop 4251) (LDF1399.drop 4251) (ADF1399.drop 4251) 4251 250 XDF1399_16) := by
  unfold XDF1399_17 XDF1399_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_18 : Q.Le XDF1399_18 (LwS gDF1399 (UDF1399.drop 4501) (LDF1399.drop 4501) (ADF1399.drop 4501) 4501 250 XDF1399_17) := by
  unfold XDF1399_18 XDF1399_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_19 : Q.Le XDF1399_19 (LwS gDF1399 (UDF1399.drop 4751) (LDF1399.drop 4751) (ADF1399.drop 4751) 4751 250 XDF1399_18) := by
  unfold XDF1399_19 XDF1399_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_20 : Q.Le XDF1399_20 (LwS gDF1399 (UDF1399.drop 5001) (LDF1399.drop 5001) (ADF1399.drop 5001) 5001 250 XDF1399_19) := by
  unfold XDF1399_20 XDF1399_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_21 : Q.Le XDF1399_21 (LwS gDF1399 (UDF1399.drop 5251) (LDF1399.drop 5251) (ADF1399.drop 5251) 5251 250 XDF1399_20) := by
  unfold XDF1399_21 XDF1399_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_22 : Q.Le XDF1399_22 (LwS gDF1399 (UDF1399.drop 5501) (LDF1399.drop 5501) (ADF1399.drop 5501) 5501 250 XDF1399_21) := by
  unfold XDF1399_22 XDF1399_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_23 : Q.Le XDF1399_23 (LwS gDF1399 (UDF1399.drop 5751) (LDF1399.drop 5751) (ADF1399.drop 5751) 5751 250 XDF1399_22) := by
  unfold XDF1399_23 XDF1399_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_24 : Q.Le XDF1399_24 (LwS gDF1399 (UDF1399.drop 6001) (LDF1399.drop 6001) (ADF1399.drop 6001) 6001 250 XDF1399_23) := by
  unfold XDF1399_24 XDF1399_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_25 : Q.Le XDF1399_25 (LwS gDF1399 (UDF1399.drop 6251) (LDF1399.drop 6251) (ADF1399.drop 6251) 6251 250 XDF1399_24) := by
  unfold XDF1399_25 XDF1399_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_26 : Q.Le XDF1399_26 (LwS gDF1399 (UDF1399.drop 6501) (LDF1399.drop 6501) (ADF1399.drop 6501) 6501 250 XDF1399_25) := by
  unfold XDF1399_26 XDF1399_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_27 : Q.Le XDF1399_27 (LwS gDF1399 (UDF1399.drop 6751) (LDF1399.drop 6751) (ADF1399.drop 6751) 6751 250 XDF1399_26) := by
  unfold XDF1399_27 XDF1399_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_28 : Q.Le XDF1399_28 (LwS gDF1399 (UDF1399.drop 7001) (LDF1399.drop 7001) (ADF1399.drop 7001) 7001 250 XDF1399_27) := by
  unfold XDF1399_28 XDF1399_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_29 : Q.Le XDF1399_29 (LwS gDF1399 (UDF1399.drop 7251) (LDF1399.drop 7251) (ADF1399.drop 7251) 7251 250 XDF1399_28) := by
  unfold XDF1399_29 XDF1399_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_30 : Q.Le XDF1399_30 (LwS gDF1399 (UDF1399.drop 7501) (LDF1399.drop 7501) (ADF1399.drop 7501) 7501 250 XDF1399_29) := by
  unfold XDF1399_30 XDF1399_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_31 : Q.Le XDF1399_31 (LwS gDF1399 (UDF1399.drop 7751) (LDF1399.drop 7751) (ADF1399.drop 7751) 7751 246 XDF1399_30) := by
  unfold XDF1399_31 XDF1399_30; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
