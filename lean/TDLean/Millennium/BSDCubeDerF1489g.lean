/-
  TDLean.Millennium.BSDCubeDerF1489g -- kernel checks `lwFDF1489_34` … `lwFDF1489_46` of `BSDCubeDerF1489` (generated; see `BSDCubeDerF1489`).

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
theorem lwFDF1489_34 : Q.Le XDF1489_34 (LwS gDF1489 (UDF1489.drop 8501) (LDF1489.drop 8501) (ADF1489.drop 8501) 8501 250 XDF1489_33) := by
  unfold XDF1489_34 XDF1489_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_35 : Q.Le XDF1489_35 (LwS gDF1489 (UDF1489.drop 8751) (LDF1489.drop 8751) (ADF1489.drop 8751) 8751 250 XDF1489_34) := by
  unfold XDF1489_35 XDF1489_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_36 : Q.Le XDF1489_36 (LwS gDF1489 (UDF1489.drop 9001) (LDF1489.drop 9001) (ADF1489.drop 9001) 9001 250 XDF1489_35) := by
  unfold XDF1489_36 XDF1489_35; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_37 : Q.Le XDF1489_37 (LwS gDF1489 (UDF1489.drop 9251) (LDF1489.drop 9251) (ADF1489.drop 9251) 9251 250 XDF1489_36) := by
  unfold XDF1489_37 XDF1489_36; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_38 : Q.Le XDF1489_38 (LwS gDF1489 (UDF1489.drop 9501) (LDF1489.drop 9501) (ADF1489.drop 9501) 9501 250 XDF1489_37) := by
  unfold XDF1489_38 XDF1489_37; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_39 : Q.Le XDF1489_39 (LwS gDF1489 (UDF1489.drop 9751) (LDF1489.drop 9751) (ADF1489.drop 9751) 9751 250 XDF1489_38) := by
  unfold XDF1489_39 XDF1489_38; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_40 : Q.Le XDF1489_40 (LwS gDF1489 (UDF1489.drop 10001) (LDF1489.drop 10001) (ADF1489.drop 10001) 10001 250 XDF1489_39) := by
  unfold XDF1489_40 XDF1489_39; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_41 : Q.Le XDF1489_41 (LwS gDF1489 (UDF1489.drop 10251) (LDF1489.drop 10251) (ADF1489.drop 10251) 10251 250 XDF1489_40) := by
  unfold XDF1489_41 XDF1489_40; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_42 : Q.Le XDF1489_42 (LwS gDF1489 (UDF1489.drop 10501) (LDF1489.drop 10501) (ADF1489.drop 10501) 10501 250 XDF1489_41) := by
  unfold XDF1489_42 XDF1489_41; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_43 : Q.Le XDF1489_43 (LwS gDF1489 (UDF1489.drop 10751) (LDF1489.drop 10751) (ADF1489.drop 10751) 10751 250 XDF1489_42) := by
  unfold XDF1489_43 XDF1489_42; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_44 : Q.Le XDF1489_44 (LwS gDF1489 (UDF1489.drop 11001) (LDF1489.drop 11001) (ADF1489.drop 11001) 11001 250 XDF1489_43) := by
  unfold XDF1489_44 XDF1489_43; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_45 : Q.Le XDF1489_45 (LwS gDF1489 (UDF1489.drop 11251) (LDF1489.drop 11251) (ADF1489.drop 11251) 11251 250 XDF1489_44) := by
  unfold XDF1489_45 XDF1489_44; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1489_46 : Q.Le XDF1489_46 (LwS gDF1489 (UDF1489.drop 11501) (LDF1489.drop 11501) (ADF1489.drop 11501) 11501 105 XDF1489_45) := by
  unfold XDF1489_46 XDF1489_45; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
