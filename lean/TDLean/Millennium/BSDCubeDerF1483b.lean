/-
  TDLean.Millennium.BSDCubeDerF1483b -- kernel checks `tUDF1483_0` … `lwFDF1483_4` of `BSDCubeDerF1483` (generated; see `BSDCubeDerF1483`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1483a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1483_0 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (0 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_1 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (400 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_2 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (800 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_3 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (1200 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_4 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (1600 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_5 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (2000 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_6 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (2400 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_7 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (2800 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_8 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (3200 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_9 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (3600 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_10 : ∀ i, i < 400 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (4000 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1483_11 : ∀ i, i < 48 → PU gDF1483 (rr 99858944 141055) 1000000 UDF1483 (4400 + i) :=
  chkU_ok gDF1483 (rr 99858944 141055) 1000000 UDF1483 48 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_0 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (0 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_1 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (400 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_2 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (800 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_3 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (1200 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_4 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (1600 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_5 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (2000 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_6 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (2400 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_7 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (2800 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_8 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (3200 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_9 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (3600 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_10 : ∀ i, i < 400 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (4000 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1483_11 : ∀ i, i < 48 → PL gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 (4400 + i) :=
  chkL_ok gDF1483 (rr 99858944 141055) e0DF1483 1000000 LDF1483 48 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1483_0 : ∀ m, m < 2000 → TbOKF (4 * (-14845201 : ℤ) + 1) trDF1483 stDF1483 pdDF1483 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1483_1 : ∀ i, i < 2000 → TbOKF (4 * (-14845201 : ℤ) + 1) trDF1483 stDF1483 pdDF1483 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1483_2 : ∀ i, i < 449 → TbOKF (4 * (-14845201 : ℤ) + 1) trDF1483 stDF1483 pdDF1483 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1483_0 : Q.Le XDF1483_0 (LwE gDF1483 UDF1483 LDF1483 ADF1483 250) := by unfold XDF1483_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_1 : Q.Le XDF1483_1 (LwS gDF1483 (UDF1483.drop 251) (LDF1483.drop 251) (ADF1483.drop 251) 251 250 XDF1483_0) := by
  unfold XDF1483_1 XDF1483_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_2 : Q.Le XDF1483_2 (LwS gDF1483 (UDF1483.drop 501) (LDF1483.drop 501) (ADF1483.drop 501) 501 250 XDF1483_1) := by
  unfold XDF1483_2 XDF1483_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_3 : Q.Le XDF1483_3 (LwS gDF1483 (UDF1483.drop 751) (LDF1483.drop 751) (ADF1483.drop 751) 751 250 XDF1483_2) := by
  unfold XDF1483_3 XDF1483_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1483_4 : Q.Le XDF1483_4 (LwS gDF1483 (UDF1483.drop 1001) (LDF1483.drop 1001) (ADF1483.drop 1001) 1001 250 XDF1483_3) := by
  unfold XDF1483_4 XDF1483_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
