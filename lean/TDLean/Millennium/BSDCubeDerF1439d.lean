/-
  TDLean.Millennium.BSDCubeDerF1439d -- kernel checks `lwFDF1439_15` … `lwFDF1439_29` of `BSDCubeDerF1439` (generated; see `BSDCubeDerF1439`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1439a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1439_15 : Q.Le XDF1439_15 (LwS gDF1439 (UDF1439.drop 3751) (LDF1439.drop 3751) (ADF1439.drop 3751) 3751 250 XDF1439_14) := by
  unfold XDF1439_15 XDF1439_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_16 : Q.Le XDF1439_16 (LwS gDF1439 (UDF1439.drop 4001) (LDF1439.drop 4001) (ADF1439.drop 4001) 4001 250 XDF1439_15) := by
  unfold XDF1439_16 XDF1439_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_17 : Q.Le XDF1439_17 (LwS gDF1439 (UDF1439.drop 4251) (LDF1439.drop 4251) (ADF1439.drop 4251) 4251 250 XDF1439_16) := by
  unfold XDF1439_17 XDF1439_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_18 : Q.Le XDF1439_18 (LwS gDF1439 (UDF1439.drop 4501) (LDF1439.drop 4501) (ADF1439.drop 4501) 4501 250 XDF1439_17) := by
  unfold XDF1439_18 XDF1439_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_19 : Q.Le XDF1439_19 (LwS gDF1439 (UDF1439.drop 4751) (LDF1439.drop 4751) (ADF1439.drop 4751) 4751 250 XDF1439_18) := by
  unfold XDF1439_19 XDF1439_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_20 : Q.Le XDF1439_20 (LwS gDF1439 (UDF1439.drop 5001) (LDF1439.drop 5001) (ADF1439.drop 5001) 5001 250 XDF1439_19) := by
  unfold XDF1439_20 XDF1439_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_21 : Q.Le XDF1439_21 (LwS gDF1439 (UDF1439.drop 5251) (LDF1439.drop 5251) (ADF1439.drop 5251) 5251 250 XDF1439_20) := by
  unfold XDF1439_21 XDF1439_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_22 : Q.Le XDF1439_22 (LwS gDF1439 (UDF1439.drop 5501) (LDF1439.drop 5501) (ADF1439.drop 5501) 5501 250 XDF1439_21) := by
  unfold XDF1439_22 XDF1439_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_23 : Q.Le XDF1439_23 (LwS gDF1439 (UDF1439.drop 5751) (LDF1439.drop 5751) (ADF1439.drop 5751) 5751 250 XDF1439_22) := by
  unfold XDF1439_23 XDF1439_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_24 : Q.Le XDF1439_24 (LwS gDF1439 (UDF1439.drop 6001) (LDF1439.drop 6001) (ADF1439.drop 6001) 6001 250 XDF1439_23) := by
  unfold XDF1439_24 XDF1439_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_25 : Q.Le XDF1439_25 (LwS gDF1439 (UDF1439.drop 6251) (LDF1439.drop 6251) (ADF1439.drop 6251) 6251 250 XDF1439_24) := by
  unfold XDF1439_25 XDF1439_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_26 : Q.Le XDF1439_26 (LwS gDF1439 (UDF1439.drop 6501) (LDF1439.drop 6501) (ADF1439.drop 6501) 6501 250 XDF1439_25) := by
  unfold XDF1439_26 XDF1439_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_27 : Q.Le XDF1439_27 (LwS gDF1439 (UDF1439.drop 6751) (LDF1439.drop 6751) (ADF1439.drop 6751) 6751 250 XDF1439_26) := by
  unfold XDF1439_27 XDF1439_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_28 : Q.Le XDF1439_28 (LwS gDF1439 (UDF1439.drop 7001) (LDF1439.drop 7001) (ADF1439.drop 7001) 7001 250 XDF1439_27) := by
  unfold XDF1439_28 XDF1439_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_29 : Q.Le XDF1439_29 (LwS gDF1439 (UDF1439.drop 7251) (LDF1439.drop 7251) (ADF1439.drop 7251) 7251 227 XDF1439_28) := by
  unfold XDF1439_29 XDF1439_28; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
