/-
  TDLean.Millennium.BSDCubeDerF1381d -- kernel checks `lwFDF1381_20` … `lwFDF1381_37` of `BSDCubeDerF1381` (generated; see `BSDCubeDerF1381`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1381a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1381_20 : Q.Le XDF1381_20 (LwS gDF1381 (UDF1381.drop 5001) (LDF1381.drop 5001) (ADF1381.drop 5001) 5001 250 XDF1381_19) := by
  unfold XDF1381_20 XDF1381_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_21 : Q.Le XDF1381_21 (LwS gDF1381 (UDF1381.drop 5251) (LDF1381.drop 5251) (ADF1381.drop 5251) 5251 250 XDF1381_20) := by
  unfold XDF1381_21 XDF1381_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_22 : Q.Le XDF1381_22 (LwS gDF1381 (UDF1381.drop 5501) (LDF1381.drop 5501) (ADF1381.drop 5501) 5501 250 XDF1381_21) := by
  unfold XDF1381_22 XDF1381_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_23 : Q.Le XDF1381_23 (LwS gDF1381 (UDF1381.drop 5751) (LDF1381.drop 5751) (ADF1381.drop 5751) 5751 250 XDF1381_22) := by
  unfold XDF1381_23 XDF1381_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_24 : Q.Le XDF1381_24 (LwS gDF1381 (UDF1381.drop 6001) (LDF1381.drop 6001) (ADF1381.drop 6001) 6001 250 XDF1381_23) := by
  unfold XDF1381_24 XDF1381_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_25 : Q.Le XDF1381_25 (LwS gDF1381 (UDF1381.drop 6251) (LDF1381.drop 6251) (ADF1381.drop 6251) 6251 250 XDF1381_24) := by
  unfold XDF1381_25 XDF1381_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_26 : Q.Le XDF1381_26 (LwS gDF1381 (UDF1381.drop 6501) (LDF1381.drop 6501) (ADF1381.drop 6501) 6501 250 XDF1381_25) := by
  unfold XDF1381_26 XDF1381_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_27 : Q.Le XDF1381_27 (LwS gDF1381 (UDF1381.drop 6751) (LDF1381.drop 6751) (ADF1381.drop 6751) 6751 250 XDF1381_26) := by
  unfold XDF1381_27 XDF1381_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_28 : Q.Le XDF1381_28 (LwS gDF1381 (UDF1381.drop 7001) (LDF1381.drop 7001) (ADF1381.drop 7001) 7001 250 XDF1381_27) := by
  unfold XDF1381_28 XDF1381_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_29 : Q.Le XDF1381_29 (LwS gDF1381 (UDF1381.drop 7251) (LDF1381.drop 7251) (ADF1381.drop 7251) 7251 250 XDF1381_28) := by
  unfold XDF1381_29 XDF1381_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_30 : Q.Le XDF1381_30 (LwS gDF1381 (UDF1381.drop 7501) (LDF1381.drop 7501) (ADF1381.drop 7501) 7501 250 XDF1381_29) := by
  unfold XDF1381_30 XDF1381_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_31 : Q.Le XDF1381_31 (LwS gDF1381 (UDF1381.drop 7751) (LDF1381.drop 7751) (ADF1381.drop 7751) 7751 250 XDF1381_30) := by
  unfold XDF1381_31 XDF1381_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_32 : Q.Le XDF1381_32 (LwS gDF1381 (UDF1381.drop 8001) (LDF1381.drop 8001) (ADF1381.drop 8001) 8001 250 XDF1381_31) := by
  unfold XDF1381_32 XDF1381_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_33 : Q.Le XDF1381_33 (LwS gDF1381 (UDF1381.drop 8251) (LDF1381.drop 8251) (ADF1381.drop 8251) 8251 250 XDF1381_32) := by
  unfold XDF1381_33 XDF1381_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_34 : Q.Le XDF1381_34 (LwS gDF1381 (UDF1381.drop 8501) (LDF1381.drop 8501) (ADF1381.drop 8501) 8501 250 XDF1381_33) := by
  unfold XDF1381_34 XDF1381_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_35 : Q.Le XDF1381_35 (LwS gDF1381 (UDF1381.drop 8751) (LDF1381.drop 8751) (ADF1381.drop 8751) 8751 250 XDF1381_34) := by
  unfold XDF1381_35 XDF1381_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_36 : Q.Le XDF1381_36 (LwS gDF1381 (UDF1381.drop 9001) (LDF1381.drop 9001) (ADF1381.drop 9001) 9001 250 XDF1381_35) := by
  unfold XDF1381_36 XDF1381_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_37 : Q.Le XDF1381_37 (LwS gDF1381 (UDF1381.drop 9251) (LDF1381.drop 9251) (ADF1381.drop 9251) 9251 78 XDF1381_36) := by
  unfold XDF1381_37 XDF1381_36; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
