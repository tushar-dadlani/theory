/-
  TDLean.Millennium.BSDCubeDerF1201b -- kernel checks `tUDF1201_0` … `lwFDF1201_6` of `BSDCubeDerF1201` (generated; see `BSDCubeDerF1201`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1201a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1201_0 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (0 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_1 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (400 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_2 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (800 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_3 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (1200 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_4 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (1600 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_5 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (2000 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_6 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (2400 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_7 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (2800 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_8 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (3200 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_9 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (3600 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_10 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (4000 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_11 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (4400 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_12 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (4800 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_13 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (5200 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_14 : ∀ i, i < 400 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (5600 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 400 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1201_15 : ∀ i, i < 240 → PU gDF1201 (rr 99899432 100567) 1000000 UDF1201 (6000 + i) :=
  chkU_ok gDF1201 (rr 99899432 100567) 1000000 UDF1201 240 6000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_0 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (0 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_1 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (400 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_2 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (800 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_3 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (1200 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_4 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (1600 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_5 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (2000 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_6 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (2400 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_7 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (2800 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_8 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (3200 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_9 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (3600 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_10 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (4000 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_11 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (4400 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_12 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (4800 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_13 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (5200 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_14 : ∀ i, i < 400 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (5600 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 400 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1201_15 : ∀ i, i < 240 → PL gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 (6000 + i) :=
  chkL_ok gDF1201 (rr 99899432 100567) e0DF1201 1000000 LDF1201 240 6000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1201_0 : ∀ m, m < 2000 → TbOKF (4 * (-9736207 : ℤ) + 1) trDF1201 stDF1201 pdDF1201 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1201_1 : ∀ i, i < 2000 → TbOKF (4 * (-9736207 : ℤ) + 1) trDF1201 stDF1201 pdDF1201 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1201_2 : ∀ i, i < 2000 → TbOKF (4 * (-9736207 : ℤ) + 1) trDF1201 stDF1201 pdDF1201 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1201_3 : ∀ i, i < 241 → TbOKF (4 * (-9736207 : ℤ) + 1) trDF1201 stDF1201 pdDF1201 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1201_0 : Q.Le XDF1201_0 (LwE gDF1201 UDF1201 LDF1201 ADF1201 250) := by unfold XDF1201_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_1 : Q.Le XDF1201_1 (LwS gDF1201 (UDF1201.drop 251) (LDF1201.drop 251) (ADF1201.drop 251) 251 250 XDF1201_0) := by
  unfold XDF1201_1 XDF1201_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_2 : Q.Le XDF1201_2 (LwS gDF1201 (UDF1201.drop 501) (LDF1201.drop 501) (ADF1201.drop 501) 501 250 XDF1201_1) := by
  unfold XDF1201_2 XDF1201_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_3 : Q.Le XDF1201_3 (LwS gDF1201 (UDF1201.drop 751) (LDF1201.drop 751) (ADF1201.drop 751) 751 250 XDF1201_2) := by
  unfold XDF1201_3 XDF1201_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_4 : Q.Le XDF1201_4 (LwS gDF1201 (UDF1201.drop 1001) (LDF1201.drop 1001) (ADF1201.drop 1001) 1001 250 XDF1201_3) := by
  unfold XDF1201_4 XDF1201_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_5 : Q.Le XDF1201_5 (LwS gDF1201 (UDF1201.drop 1251) (LDF1201.drop 1251) (ADF1201.drop 1251) 1251 250 XDF1201_4) := by
  unfold XDF1201_5 XDF1201_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1201_6 : Q.Le XDF1201_6 (LwS gDF1201 (UDF1201.drop 1501) (LDF1201.drop 1501) (ADF1201.drop 1501) 1501 250 XDF1201_5) := by
  unfold XDF1201_6 XDF1201_5; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
