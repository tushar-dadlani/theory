/-
  TDLean.Millennium.BSDCubeDerF571b -- kernel checks `tUDF571_0` … `lwFDF571_10` of `BSDCubeDerF571` (generated; see `BSDCubeDerF571`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF571a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF571_0 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (0 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_1 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (400 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_2 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (800 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_3 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (1200 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_4 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (1600 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_5 : ∀ i, i < 400 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (2000 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF571_6 : ∀ i, i < 270 → PU gDF571 (rr 99788545 211454) 1000000 UDF571 (2400 + i) :=
  chkU_ok gDF571 (rr 99788545 211454) 1000000 UDF571 270 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_0 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (0 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_1 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (400 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_2 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (800 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_3 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (1200 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_4 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (1600 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_5 : ∀ i, i < 400 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (2000 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF571_6 : ∀ i, i < 270 → PL gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 (2400 + i) :=
  chkL_ok gDF571 (rr 99788545 211454) e0DF571 1000000 LDF571 270 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF571_0 : ∀ m, m < 2000 → TbOKF (4 * (-2200777 : ℤ) + 1) trDF571 stDF571 pdDF571 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF571_1 : ∀ i, i < 671 → TbOKF (4 * (-2200777 : ℤ) + 1) trDF571 stDF571 pdDF571 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF571_0 : Q.Le XDF571_0 (LwE gDF571 UDF571 LDF571 ADF571 250) := by unfold XDF571_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_1 : Q.Le XDF571_1 (LwS gDF571 (UDF571.drop 251) (LDF571.drop 251) (ADF571.drop 251) 251 250 XDF571_0) := by
  unfold XDF571_1 XDF571_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_2 : Q.Le XDF571_2 (LwS gDF571 (UDF571.drop 501) (LDF571.drop 501) (ADF571.drop 501) 501 250 XDF571_1) := by
  unfold XDF571_2 XDF571_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_3 : Q.Le XDF571_3 (LwS gDF571 (UDF571.drop 751) (LDF571.drop 751) (ADF571.drop 751) 751 250 XDF571_2) := by
  unfold XDF571_3 XDF571_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_4 : Q.Le XDF571_4 (LwS gDF571 (UDF571.drop 1001) (LDF571.drop 1001) (ADF571.drop 1001) 1001 250 XDF571_3) := by
  unfold XDF571_4 XDF571_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_5 : Q.Le XDF571_5 (LwS gDF571 (UDF571.drop 1251) (LDF571.drop 1251) (ADF571.drop 1251) 1251 250 XDF571_4) := by
  unfold XDF571_5 XDF571_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_6 : Q.Le XDF571_6 (LwS gDF571 (UDF571.drop 1501) (LDF571.drop 1501) (ADF571.drop 1501) 1501 250 XDF571_5) := by
  unfold XDF571_6 XDF571_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_7 : Q.Le XDF571_7 (LwS gDF571 (UDF571.drop 1751) (LDF571.drop 1751) (ADF571.drop 1751) 1751 250 XDF571_6) := by
  unfold XDF571_7 XDF571_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_8 : Q.Le XDF571_8 (LwS gDF571 (UDF571.drop 2001) (LDF571.drop 2001) (ADF571.drop 2001) 2001 250 XDF571_7) := by
  unfold XDF571_8 XDF571_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_9 : Q.Le XDF571_9 (LwS gDF571 (UDF571.drop 2251) (LDF571.drop 2251) (ADF571.drop 2251) 2251 250 XDF571_8) := by
  unfold XDF571_9 XDF571_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF571_10 : Q.Le XDF571_10 (LwS gDF571 (UDF571.drop 2501) (LDF571.drop 2501) (ADF571.drop 2501) 2501 170 XDF571_9) := by
  unfold XDF571_10 XDF571_9; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
