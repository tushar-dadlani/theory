/-
  TDLean.Millennium.BSDCubeDerF1223d -- kernel checks `lwFDF1223_18` … `lwFDF1223_33` of `BSDCubeDerF1223` (generated; see `BSDCubeDerF1223`).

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
theorem lwFDF1223_18 : Q.Le XDF1223_18 (LwS gDF1223 (UDF1223.drop 4501) (LDF1223.drop 4501) (ADF1223.drop 4501) 4501 250 XDF1223_17) := by
  unfold XDF1223_18 XDF1223_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_19 : Q.Le XDF1223_19 (LwS gDF1223 (UDF1223.drop 4751) (LDF1223.drop 4751) (ADF1223.drop 4751) 4751 250 XDF1223_18) := by
  unfold XDF1223_19 XDF1223_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_20 : Q.Le XDF1223_20 (LwS gDF1223 (UDF1223.drop 5001) (LDF1223.drop 5001) (ADF1223.drop 5001) 5001 250 XDF1223_19) := by
  unfold XDF1223_20 XDF1223_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_21 : Q.Le XDF1223_21 (LwS gDF1223 (UDF1223.drop 5251) (LDF1223.drop 5251) (ADF1223.drop 5251) 5251 250 XDF1223_20) := by
  unfold XDF1223_21 XDF1223_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_22 : Q.Le XDF1223_22 (LwS gDF1223 (UDF1223.drop 5501) (LDF1223.drop 5501) (ADF1223.drop 5501) 5501 250 XDF1223_21) := by
  unfold XDF1223_22 XDF1223_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_23 : Q.Le XDF1223_23 (LwS gDF1223 (UDF1223.drop 5751) (LDF1223.drop 5751) (ADF1223.drop 5751) 5751 250 XDF1223_22) := by
  unfold XDF1223_23 XDF1223_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_24 : Q.Le XDF1223_24 (LwS gDF1223 (UDF1223.drop 6001) (LDF1223.drop 6001) (ADF1223.drop 6001) 6001 250 XDF1223_23) := by
  unfold XDF1223_24 XDF1223_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_25 : Q.Le XDF1223_25 (LwS gDF1223 (UDF1223.drop 6251) (LDF1223.drop 6251) (ADF1223.drop 6251) 6251 250 XDF1223_24) := by
  unfold XDF1223_25 XDF1223_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_26 : Q.Le XDF1223_26 (LwS gDF1223 (UDF1223.drop 6501) (LDF1223.drop 6501) (ADF1223.drop 6501) 6501 250 XDF1223_25) := by
  unfold XDF1223_26 XDF1223_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_27 : Q.Le XDF1223_27 (LwS gDF1223 (UDF1223.drop 6751) (LDF1223.drop 6751) (ADF1223.drop 6751) 6751 250 XDF1223_26) := by
  unfold XDF1223_27 XDF1223_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_28 : Q.Le XDF1223_28 (LwS gDF1223 (UDF1223.drop 7001) (LDF1223.drop 7001) (ADF1223.drop 7001) 7001 250 XDF1223_27) := by
  unfold XDF1223_28 XDF1223_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_29 : Q.Le XDF1223_29 (LwS gDF1223 (UDF1223.drop 7251) (LDF1223.drop 7251) (ADF1223.drop 7251) 7251 250 XDF1223_28) := by
  unfold XDF1223_29 XDF1223_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_30 : Q.Le XDF1223_30 (LwS gDF1223 (UDF1223.drop 7501) (LDF1223.drop 7501) (ADF1223.drop 7501) 7501 250 XDF1223_29) := by
  unfold XDF1223_30 XDF1223_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_31 : Q.Le XDF1223_31 (LwS gDF1223 (UDF1223.drop 7751) (LDF1223.drop 7751) (ADF1223.drop 7751) 7751 250 XDF1223_30) := by
  unfold XDF1223_31 XDF1223_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_32 : Q.Le XDF1223_32 (LwS gDF1223 (UDF1223.drop 8001) (LDF1223.drop 8001) (ADF1223.drop 8001) 8001 250 XDF1223_31) := by
  unfold XDF1223_32 XDF1223_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_33 : Q.Le XDF1223_33 (LwS gDF1223 (UDF1223.drop 8251) (LDF1223.drop 8251) (ADF1223.drop 8251) 8251 11 XDF1223_32) := by
  unfold XDF1223_33 XDF1223_32; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
