/-
  TDLean.Millennium.BSDCubeDerF1129d -- kernel checks `lwFDF1129_17` … `lwFDF1129_32` of `BSDCubeDerF1129` (generated; see `BSDCubeDerF1129`).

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
theorem lwFDF1129_17 : Q.Le XDF1129_17 (LwS gDF1129 (UDF1129.drop 4251) (LDF1129.drop 4251) (ADF1129.drop 4251) 4251 250 XDF1129_16) := by
  unfold XDF1129_17 XDF1129_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_18 : Q.Le XDF1129_18 (LwS gDF1129 (UDF1129.drop 4501) (LDF1129.drop 4501) (ADF1129.drop 4501) 4501 250 XDF1129_17) := by
  unfold XDF1129_18 XDF1129_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_19 : Q.Le XDF1129_19 (LwS gDF1129 (UDF1129.drop 4751) (LDF1129.drop 4751) (ADF1129.drop 4751) 4751 250 XDF1129_18) := by
  unfold XDF1129_19 XDF1129_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_20 : Q.Le XDF1129_20 (LwS gDF1129 (UDF1129.drop 5001) (LDF1129.drop 5001) (ADF1129.drop 5001) 5001 250 XDF1129_19) := by
  unfold XDF1129_20 XDF1129_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_21 : Q.Le XDF1129_21 (LwS gDF1129 (UDF1129.drop 5251) (LDF1129.drop 5251) (ADF1129.drop 5251) 5251 250 XDF1129_20) := by
  unfold XDF1129_21 XDF1129_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_22 : Q.Le XDF1129_22 (LwS gDF1129 (UDF1129.drop 5501) (LDF1129.drop 5501) (ADF1129.drop 5501) 5501 250 XDF1129_21) := by
  unfold XDF1129_22 XDF1129_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_23 : Q.Le XDF1129_23 (LwS gDF1129 (UDF1129.drop 5751) (LDF1129.drop 5751) (ADF1129.drop 5751) 5751 250 XDF1129_22) := by
  unfold XDF1129_23 XDF1129_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_24 : Q.Le XDF1129_24 (LwS gDF1129 (UDF1129.drop 6001) (LDF1129.drop 6001) (ADF1129.drop 6001) 6001 250 XDF1129_23) := by
  unfold XDF1129_24 XDF1129_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_25 : Q.Le XDF1129_25 (LwS gDF1129 (UDF1129.drop 6251) (LDF1129.drop 6251) (ADF1129.drop 6251) 6251 250 XDF1129_24) := by
  unfold XDF1129_25 XDF1129_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_26 : Q.Le XDF1129_26 (LwS gDF1129 (UDF1129.drop 6501) (LDF1129.drop 6501) (ADF1129.drop 6501) 6501 250 XDF1129_25) := by
  unfold XDF1129_26 XDF1129_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_27 : Q.Le XDF1129_27 (LwS gDF1129 (UDF1129.drop 6751) (LDF1129.drop 6751) (ADF1129.drop 6751) 6751 250 XDF1129_26) := by
  unfold XDF1129_27 XDF1129_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_28 : Q.Le XDF1129_28 (LwS gDF1129 (UDF1129.drop 7001) (LDF1129.drop 7001) (ADF1129.drop 7001) 7001 250 XDF1129_27) := by
  unfold XDF1129_28 XDF1129_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_29 : Q.Le XDF1129_29 (LwS gDF1129 (UDF1129.drop 7251) (LDF1129.drop 7251) (ADF1129.drop 7251) 7251 250 XDF1129_28) := by
  unfold XDF1129_29 XDF1129_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_30 : Q.Le XDF1129_30 (LwS gDF1129 (UDF1129.drop 7501) (LDF1129.drop 7501) (ADF1129.drop 7501) 7501 250 XDF1129_29) := by
  unfold XDF1129_30 XDF1129_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_31 : Q.Le XDF1129_31 (LwS gDF1129 (UDF1129.drop 7751) (LDF1129.drop 7751) (ADF1129.drop 7751) 7751 250 XDF1129_30) := by
  unfold XDF1129_31 XDF1129_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_32 : Q.Le XDF1129_32 (LwS gDF1129 (UDF1129.drop 8001) (LDF1129.drop 8001) (ADF1129.drop 8001) 8001 213 XDF1129_31) := by
  unfold XDF1129_32 XDF1129_31; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
