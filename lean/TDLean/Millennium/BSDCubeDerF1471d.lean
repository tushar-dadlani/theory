/-
  TDLean.Millennium.BSDCubeDerF1471d -- kernel checks `lwFDF1471_18` … `lwFDF1471_33` of `BSDCubeDerF1471` (generated; see `BSDCubeDerF1471`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1471a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1471_18 : Q.Le XDF1471_18 (LwS gDF1471 (UDF1471.drop 4501) (LDF1471.drop 4501) (ADF1471.drop 4501) 4501 250 XDF1471_17) := by
  unfold XDF1471_18 XDF1471_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_19 : Q.Le XDF1471_19 (LwS gDF1471 (UDF1471.drop 4751) (LDF1471.drop 4751) (ADF1471.drop 4751) 4751 250 XDF1471_18) := by
  unfold XDF1471_19 XDF1471_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_20 : Q.Le XDF1471_20 (LwS gDF1471 (UDF1471.drop 5001) (LDF1471.drop 5001) (ADF1471.drop 5001) 5001 250 XDF1471_19) := by
  unfold XDF1471_20 XDF1471_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_21 : Q.Le XDF1471_21 (LwS gDF1471 (UDF1471.drop 5251) (LDF1471.drop 5251) (ADF1471.drop 5251) 5251 250 XDF1471_20) := by
  unfold XDF1471_21 XDF1471_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_22 : Q.Le XDF1471_22 (LwS gDF1471 (UDF1471.drop 5501) (LDF1471.drop 5501) (ADF1471.drop 5501) 5501 250 XDF1471_21) := by
  unfold XDF1471_22 XDF1471_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_23 : Q.Le XDF1471_23 (LwS gDF1471 (UDF1471.drop 5751) (LDF1471.drop 5751) (ADF1471.drop 5751) 5751 250 XDF1471_22) := by
  unfold XDF1471_23 XDF1471_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_24 : Q.Le XDF1471_24 (LwS gDF1471 (UDF1471.drop 6001) (LDF1471.drop 6001) (ADF1471.drop 6001) 6001 250 XDF1471_23) := by
  unfold XDF1471_24 XDF1471_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_25 : Q.Le XDF1471_25 (LwS gDF1471 (UDF1471.drop 6251) (LDF1471.drop 6251) (ADF1471.drop 6251) 6251 250 XDF1471_24) := by
  unfold XDF1471_25 XDF1471_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_26 : Q.Le XDF1471_26 (LwS gDF1471 (UDF1471.drop 6501) (LDF1471.drop 6501) (ADF1471.drop 6501) 6501 250 XDF1471_25) := by
  unfold XDF1471_26 XDF1471_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_27 : Q.Le XDF1471_27 (LwS gDF1471 (UDF1471.drop 6751) (LDF1471.drop 6751) (ADF1471.drop 6751) 6751 250 XDF1471_26) := by
  unfold XDF1471_27 XDF1471_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_28 : Q.Le XDF1471_28 (LwS gDF1471 (UDF1471.drop 7001) (LDF1471.drop 7001) (ADF1471.drop 7001) 7001 250 XDF1471_27) := by
  unfold XDF1471_28 XDF1471_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_29 : Q.Le XDF1471_29 (LwS gDF1471 (UDF1471.drop 7251) (LDF1471.drop 7251) (ADF1471.drop 7251) 7251 250 XDF1471_28) := by
  unfold XDF1471_29 XDF1471_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_30 : Q.Le XDF1471_30 (LwS gDF1471 (UDF1471.drop 7501) (LDF1471.drop 7501) (ADF1471.drop 7501) 7501 250 XDF1471_29) := by
  unfold XDF1471_30 XDF1471_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_31 : Q.Le XDF1471_31 (LwS gDF1471 (UDF1471.drop 7751) (LDF1471.drop 7751) (ADF1471.drop 7751) 7751 250 XDF1471_30) := by
  unfold XDF1471_31 XDF1471_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_32 : Q.Le XDF1471_32 (LwS gDF1471 (UDF1471.drop 8001) (LDF1471.drop 8001) (ADF1471.drop 8001) 8001 250 XDF1471_31) := by
  unfold XDF1471_32 XDF1471_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_33 : Q.Le XDF1471_33 (LwS gDF1471 (UDF1471.drop 8251) (LDF1471.drop 8251) (ADF1471.drop 8251) 8251 157 XDF1471_32) := by
  unfold XDF1471_33 XDF1471_32; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
