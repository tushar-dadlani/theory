/-
  TDLean.Millennium.BSDCubeDerF1493d -- kernel checks `lwFDF1493_20` … `lwFDF1493_37` of `BSDCubeDerF1493` (generated; see `BSDCubeDerF1493`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1493a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem lwFDF1493_20 : Q.Le XDF1493_20 (LwS gDF1493 (UDF1493.drop 5001) (LDF1493.drop 5001) (ADF1493.drop 5001) 5001 250 XDF1493_19) := by
  unfold XDF1493_20 XDF1493_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_21 : Q.Le XDF1493_21 (LwS gDF1493 (UDF1493.drop 5251) (LDF1493.drop 5251) (ADF1493.drop 5251) 5251 250 XDF1493_20) := by
  unfold XDF1493_21 XDF1493_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_22 : Q.Le XDF1493_22 (LwS gDF1493 (UDF1493.drop 5501) (LDF1493.drop 5501) (ADF1493.drop 5501) 5501 250 XDF1493_21) := by
  unfold XDF1493_22 XDF1493_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_23 : Q.Le XDF1493_23 (LwS gDF1493 (UDF1493.drop 5751) (LDF1493.drop 5751) (ADF1493.drop 5751) 5751 250 XDF1493_22) := by
  unfold XDF1493_23 XDF1493_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_24 : Q.Le XDF1493_24 (LwS gDF1493 (UDF1493.drop 6001) (LDF1493.drop 6001) (ADF1493.drop 6001) 6001 250 XDF1493_23) := by
  unfold XDF1493_24 XDF1493_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_25 : Q.Le XDF1493_25 (LwS gDF1493 (UDF1493.drop 6251) (LDF1493.drop 6251) (ADF1493.drop 6251) 6251 250 XDF1493_24) := by
  unfold XDF1493_25 XDF1493_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_26 : Q.Le XDF1493_26 (LwS gDF1493 (UDF1493.drop 6501) (LDF1493.drop 6501) (ADF1493.drop 6501) 6501 250 XDF1493_25) := by
  unfold XDF1493_26 XDF1493_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_27 : Q.Le XDF1493_27 (LwS gDF1493 (UDF1493.drop 6751) (LDF1493.drop 6751) (ADF1493.drop 6751) 6751 250 XDF1493_26) := by
  unfold XDF1493_27 XDF1493_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_28 : Q.Le XDF1493_28 (LwS gDF1493 (UDF1493.drop 7001) (LDF1493.drop 7001) (ADF1493.drop 7001) 7001 250 XDF1493_27) := by
  unfold XDF1493_28 XDF1493_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_29 : Q.Le XDF1493_29 (LwS gDF1493 (UDF1493.drop 7251) (LDF1493.drop 7251) (ADF1493.drop 7251) 7251 250 XDF1493_28) := by
  unfold XDF1493_29 XDF1493_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_30 : Q.Le XDF1493_30 (LwS gDF1493 (UDF1493.drop 7501) (LDF1493.drop 7501) (ADF1493.drop 7501) 7501 250 XDF1493_29) := by
  unfold XDF1493_30 XDF1493_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_31 : Q.Le XDF1493_31 (LwS gDF1493 (UDF1493.drop 7751) (LDF1493.drop 7751) (ADF1493.drop 7751) 7751 250 XDF1493_30) := by
  unfold XDF1493_31 XDF1493_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_32 : Q.Le XDF1493_32 (LwS gDF1493 (UDF1493.drop 8001) (LDF1493.drop 8001) (ADF1493.drop 8001) 8001 250 XDF1493_31) := by
  unfold XDF1493_32 XDF1493_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_33 : Q.Le XDF1493_33 (LwS gDF1493 (UDF1493.drop 8251) (LDF1493.drop 8251) (ADF1493.drop 8251) 8251 250 XDF1493_32) := by
  unfold XDF1493_33 XDF1493_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_34 : Q.Le XDF1493_34 (LwS gDF1493 (UDF1493.drop 8501) (LDF1493.drop 8501) (ADF1493.drop 8501) 8501 250 XDF1493_33) := by
  unfold XDF1493_34 XDF1493_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_35 : Q.Le XDF1493_35 (LwS gDF1493 (UDF1493.drop 8751) (LDF1493.drop 8751) (ADF1493.drop 8751) 8751 250 XDF1493_34) := by
  unfold XDF1493_35 XDF1493_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_36 : Q.Le XDF1493_36 (LwS gDF1493 (UDF1493.drop 9001) (LDF1493.drop 9001) (ADF1493.drop 9001) 9001 250 XDF1493_35) := by
  unfold XDF1493_36 XDF1493_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_37 : Q.Le XDF1493_37 (LwS gDF1493 (UDF1493.drop 9251) (LDF1493.drop 9251) (ADF1493.drop 9251) 9251 59 XDF1493_36) := by
  unfold XDF1493_37 XDF1493_36; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
