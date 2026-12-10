/-
  TDLean.Millennium.BSDCubeDerF709b -- kernel checks `tUDF709_0` … `lwFDF709_9` of `BSDCubeDerF709` (generated; see `BSDCubeDerF709`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF709a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF709_0 : ∀ i, i < 400 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (0 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF709_1 : ∀ i, i < 400 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (400 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF709_2 : ∀ i, i < 400 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (800 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF709_3 : ∀ i, i < 400 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (1200 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF709_4 : ∀ i, i < 400 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (1600 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF709_5 : ∀ i, i < 339 → PU gDF709 (rr 99705129 294870) 1000000 UDF709 (2000 + i) :=
  chkU_ok gDF709 (rr 99705129 294870) 1000000 UDF709 339 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_0 : ∀ i, i < 400 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (0 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_1 : ∀ i, i < 400 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (400 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_2 : ∀ i, i < 400 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (800 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_3 : ∀ i, i < 400 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (1200 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_4 : ∀ i, i < 400 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (1600 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF709_5 : ∀ i, i < 339 → PL gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 (2000 + i) :=
  chkL_ok gDF709 (rr 99705129 294870) e0DF709 1000000 LDF709 339 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF709_0 : ∀ m, m < 2000 → TbOKF (4 * (-3393097 : ℤ) + 1) trDF709 stDF709 pdDF709 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF709_1 : ∀ i, i < 340 → TbOKF (4 * (-3393097 : ℤ) + 1) trDF709 stDF709 pdDF709 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF709_0 : Q.Le XDF709_0 (LwE gDF709 UDF709 LDF709 ADF709 250) := by unfold XDF709_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_1 : Q.Le XDF709_1 (LwS gDF709 (UDF709.drop 251) (LDF709.drop 251) (ADF709.drop 251) 251 250 XDF709_0) := by
  unfold XDF709_1 XDF709_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_2 : Q.Le XDF709_2 (LwS gDF709 (UDF709.drop 501) (LDF709.drop 501) (ADF709.drop 501) 501 250 XDF709_1) := by
  unfold XDF709_2 XDF709_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_3 : Q.Le XDF709_3 (LwS gDF709 (UDF709.drop 751) (LDF709.drop 751) (ADF709.drop 751) 751 250 XDF709_2) := by
  unfold XDF709_3 XDF709_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_4 : Q.Le XDF709_4 (LwS gDF709 (UDF709.drop 1001) (LDF709.drop 1001) (ADF709.drop 1001) 1001 250 XDF709_3) := by
  unfold XDF709_4 XDF709_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_5 : Q.Le XDF709_5 (LwS gDF709 (UDF709.drop 1251) (LDF709.drop 1251) (ADF709.drop 1251) 1251 250 XDF709_4) := by
  unfold XDF709_5 XDF709_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_6 : Q.Le XDF709_6 (LwS gDF709 (UDF709.drop 1501) (LDF709.drop 1501) (ADF709.drop 1501) 1501 250 XDF709_5) := by
  unfold XDF709_6 XDF709_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_7 : Q.Le XDF709_7 (LwS gDF709 (UDF709.drop 1751) (LDF709.drop 1751) (ADF709.drop 1751) 1751 250 XDF709_6) := by
  unfold XDF709_7 XDF709_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_8 : Q.Le XDF709_8 (LwS gDF709 (UDF709.drop 2001) (LDF709.drop 2001) (ADF709.drop 2001) 2001 250 XDF709_7) := by
  unfold XDF709_8 XDF709_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF709_9 : Q.Le XDF709_9 (LwS gDF709 (UDF709.drop 2251) (LDF709.drop 2251) (ADF709.drop 2251) 2251 89 XDF709_8) := by
  unfold XDF709_9 XDF709_8; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
