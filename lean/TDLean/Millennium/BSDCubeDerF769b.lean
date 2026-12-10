/-
  TDLean.Millennium.BSDCubeDerF769b -- kernel checks `tUDF769_0` … `lwFDF769_4` of `BSDCubeDerF769` (generated; see `BSDCubeDerF769`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF769a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF769_0 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (0 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_1 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (400 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_2 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (800 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_3 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (1200 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_4 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (1600 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_5 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (2000 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_6 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (2400 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_7 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (2800 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_8 : ∀ i, i < 400 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (3200 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF769_9 : ∀ i, i < 395 → PU gDF769 (rr 99842975 157024) 1000000 UDF769 (3600 + i) :=
  chkU_ok gDF769 (rr 99842975 157024) 1000000 UDF769 395 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_0 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (0 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_1 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (400 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_2 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (800 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_3 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (1200 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_4 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (1600 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_5 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (2000 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_6 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (2400 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_7 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (2800 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_8 : ∀ i, i < 400 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (3200 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF769_9 : ∀ i, i < 395 → PL gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 (3600 + i) :=
  chkL_ok gDF769 (rr 99842975 157024) e0DF769 1000000 LDF769 395 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF769_0 : ∀ m, m < 2000 → TbOKF (4 * (-3991687 : ℤ) + 1) trDF769 stDF769 pdDF769 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF769_1 : ∀ i, i < 1996 → TbOKF (4 * (-3991687 : ℤ) + 1) trDF769 stDF769 pdDF769 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF769_0 : Q.Le XDF769_0 (LwE gDF769 UDF769 LDF769 ADF769 250) := by unfold XDF769_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_1 : Q.Le XDF769_1 (LwS gDF769 (UDF769.drop 251) (LDF769.drop 251) (ADF769.drop 251) 251 250 XDF769_0) := by
  unfold XDF769_1 XDF769_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_2 : Q.Le XDF769_2 (LwS gDF769 (UDF769.drop 501) (LDF769.drop 501) (ADF769.drop 501) 501 250 XDF769_1) := by
  unfold XDF769_2 XDF769_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_3 : Q.Le XDF769_3 (LwS gDF769 (UDF769.drop 751) (LDF769.drop 751) (ADF769.drop 751) 751 250 XDF769_2) := by
  unfold XDF769_3 XDF769_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF769_4 : Q.Le XDF769_4 (LwS gDF769 (UDF769.drop 1001) (LDF769.drop 1001) (ADF769.drop 1001) 1001 250 XDF769_3) := by
  unfold XDF769_4 XDF769_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
