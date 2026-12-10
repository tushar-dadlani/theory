/-
  TDLean.Millennium.BSDCubeDerF701b -- kernel checks `tUDF701_0` … `lwFDF701_3` of `BSDCubeDerF701` (generated; see `BSDCubeDerF701`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF701a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF701_0 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (0 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_1 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (400 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_2 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (800 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_3 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (1200 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_4 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (1600 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_5 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (2000 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_6 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (2400 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_7 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (2800 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_8 : ∀ i, i < 400 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (3200 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF701_9 : ∀ i, i < 42 → PU gDF701 (rr 99827674 172325) 1000000 UDF701 (3600 + i) :=
  chkU_ok gDF701 (rr 99827674 172325) 1000000 UDF701 42 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_0 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (0 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_1 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (400 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_2 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (800 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_3 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (1200 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_4 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (1600 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_5 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (2000 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_6 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (2400 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_7 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (2800 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_8 : ∀ i, i < 400 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (3200 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF701_9 : ∀ i, i < 42 → PL gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 (3600 + i) :=
  chkL_ok gDF701 (rr 99827674 172325) e0DF701 1000000 LDF701 42 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF701_0 : ∀ m, m < 2000 → TbOKF (4 * (-3316957 : ℤ) + 1) trDF701 stDF701 pdDF701 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF701_1 : ∀ i, i < 1643 → TbOKF (4 * (-3316957 : ℤ) + 1) trDF701 stDF701 pdDF701 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF701_0 : Q.Le XDF701_0 (LwE gDF701 UDF701 LDF701 ADF701 250) := by unfold XDF701_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_1 : Q.Le XDF701_1 (LwS gDF701 (UDF701.drop 251) (LDF701.drop 251) (ADF701.drop 251) 251 250 XDF701_0) := by
  unfold XDF701_1 XDF701_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_2 : Q.Le XDF701_2 (LwS gDF701 (UDF701.drop 501) (LDF701.drop 501) (ADF701.drop 501) 501 250 XDF701_1) := by
  unfold XDF701_2 XDF701_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF701_3 : Q.Le XDF701_3 (LwS gDF701 (UDF701.drop 751) (LDF701.drop 751) (ADF701.drop 751) 751 250 XDF701_2) := by
  unfold XDF701_3 XDF701_2; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
