/-
  TDLean.Millennium.BSDCubeDerF1489f -- kernel checks `lwFDF1489_24` … `lwFDF1489_33` of `BSDCubeDerF1489` (generated; see `BSDCubeDerF1489`).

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
theorem lwFDF1489_24 : Q.Le XDF1489_24 (LwS gDF1489 (UDF1489.drop 6001) (LDF1489.drop 6001) (ADF1489.drop 6001) 6001 250 XDF1489_23) := by
  unfold XDF1489_24 XDF1489_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_25 : Q.Le XDF1489_25 (LwS gDF1489 (UDF1489.drop 6251) (LDF1489.drop 6251) (ADF1489.drop 6251) 6251 250 XDF1489_24) := by
  unfold XDF1489_25 XDF1489_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_26 : Q.Le XDF1489_26 (LwS gDF1489 (UDF1489.drop 6501) (LDF1489.drop 6501) (ADF1489.drop 6501) 6501 250 XDF1489_25) := by
  unfold XDF1489_26 XDF1489_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_27 : Q.Le XDF1489_27 (LwS gDF1489 (UDF1489.drop 6751) (LDF1489.drop 6751) (ADF1489.drop 6751) 6751 250 XDF1489_26) := by
  unfold XDF1489_27 XDF1489_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_28 : Q.Le XDF1489_28 (LwS gDF1489 (UDF1489.drop 7001) (LDF1489.drop 7001) (ADF1489.drop 7001) 7001 250 XDF1489_27) := by
  unfold XDF1489_28 XDF1489_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_29 : Q.Le XDF1489_29 (LwS gDF1489 (UDF1489.drop 7251) (LDF1489.drop 7251) (ADF1489.drop 7251) 7251 250 XDF1489_28) := by
  unfold XDF1489_29 XDF1489_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_30 : Q.Le XDF1489_30 (LwS gDF1489 (UDF1489.drop 7501) (LDF1489.drop 7501) (ADF1489.drop 7501) 7501 250 XDF1489_29) := by
  unfold XDF1489_30 XDF1489_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_31 : Q.Le XDF1489_31 (LwS gDF1489 (UDF1489.drop 7751) (LDF1489.drop 7751) (ADF1489.drop 7751) 7751 250 XDF1489_30) := by
  unfold XDF1489_31 XDF1489_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_32 : Q.Le XDF1489_32 (LwS gDF1489 (UDF1489.drop 8001) (LDF1489.drop 8001) (ADF1489.drop 8001) 8001 250 XDF1489_31) := by
  unfold XDF1489_32 XDF1489_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_33 : Q.Le XDF1489_33 (LwS gDF1489 (UDF1489.drop 8251) (LDF1489.drop 8251) (ADF1489.drop 8251) 8251 250 XDF1489_32) := by
  unfold XDF1489_33 XDF1489_32; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
