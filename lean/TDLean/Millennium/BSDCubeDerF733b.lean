/-
  TDLean.Millennium.BSDCubeDerF733b -- kernel checks `tUDF733_0` … `lwFDF733_4` of `BSDCubeDerF733` (generated; see `BSDCubeDerF733`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF733a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF733_0 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (0 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_1 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (400 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_2 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (800 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_3 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (1200 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_4 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (1600 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_5 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (2000 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_6 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (2400 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_7 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (2800 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_8 : ∀ i, i < 400 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (3200 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF733_9 : ∀ i, i < 208 → PU gDF733 (rr 99835213 164786) 1000000 UDF733 (3600 + i) :=
  chkU_ok gDF733 (rr 99835213 164786) 1000000 UDF733 208 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_0 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (0 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_1 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (400 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_2 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (800 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_3 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (1200 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_4 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (1600 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_5 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (2000 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_6 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (2400 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_7 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (2800 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_8 : ∀ i, i < 400 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (3200 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF733_9 : ∀ i, i < 208 → PL gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 (3600 + i) :=
  chkL_ok gDF733 (rr 99835213 164786) e0DF733 1000000 LDF733 208 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF733_0 : ∀ m, m < 2000 → TbOKF (4 * (-3626701 : ℤ) + 1) trDF733 stDF733 pdDF733 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF733_1 : ∀ i, i < 1809 → TbOKF (4 * (-3626701 : ℤ) + 1) trDF733 stDF733 pdDF733 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF733_0 : Q.Le XDF733_0 (LwE gDF733 UDF733 LDF733 ADF733 250) := by unfold XDF733_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_1 : Q.Le XDF733_1 (LwS gDF733 (UDF733.drop 251) (LDF733.drop 251) (ADF733.drop 251) 251 250 XDF733_0) := by
  unfold XDF733_1 XDF733_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_2 : Q.Le XDF733_2 (LwS gDF733 (UDF733.drop 501) (LDF733.drop 501) (ADF733.drop 501) 501 250 XDF733_1) := by
  unfold XDF733_2 XDF733_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_3 : Q.Le XDF733_3 (LwS gDF733 (UDF733.drop 751) (LDF733.drop 751) (ADF733.drop 751) 751 250 XDF733_2) := by
  unfold XDF733_3 XDF733_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF733_4 : Q.Le XDF733_4 (LwS gDF733 (UDF733.drop 1001) (LDF733.drop 1001) (ADF733.drop 1001) 1001 250 XDF733_3) := by
  unfold XDF733_4 XDF733_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
