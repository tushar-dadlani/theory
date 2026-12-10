/-
  TDLean.Millennium.BSDCubeDerF997b -- kernel checks `tUDF997_0` … `lwFDF997_10` of `BSDCubeDerF997` (generated; see `BSDCubeDerF997`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF997a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF997_0 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (0 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_1 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (400 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_2 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (800 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_3 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (1200 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_4 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (1600 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_5 : ∀ i, i < 400 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (2000 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF997_6 : ∀ i, i < 291 → PU gDF997 (rr 99790207 209792) 1000000 UDF997 (2400 + i) :=
  chkU_ok gDF997 (rr 99790207 209792) 1000000 UDF997 291 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_0 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (0 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_1 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (400 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_2 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (800 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_3 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (1200 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_4 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (1600 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_5 : ∀ i, i < 400 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (2000 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF997_6 : ∀ i, i < 291 → PL gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 (2400 + i) :=
  chkL_ok gDF997 (rr 99790207 209792) e0DF997 1000000 LDF997 291 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF997_0 : ∀ m, m < 2000 → TbOKF (4 * (-6709561 : ℤ) + 1) trDF997 stDF997 pdDF997 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF997_1 : ∀ i, i < 692 → TbOKF (4 * (-6709561 : ℤ) + 1) trDF997 stDF997 pdDF997 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF997_0 : Q.Le XDF997_0 (LwE gDF997 UDF997 LDF997 ADF997 250) := by unfold XDF997_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_1 : Q.Le XDF997_1 (LwS gDF997 (UDF997.drop 251) (LDF997.drop 251) (ADF997.drop 251) 251 250 XDF997_0) := by
  unfold XDF997_1 XDF997_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_2 : Q.Le XDF997_2 (LwS gDF997 (UDF997.drop 501) (LDF997.drop 501) (ADF997.drop 501) 501 250 XDF997_1) := by
  unfold XDF997_2 XDF997_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_3 : Q.Le XDF997_3 (LwS gDF997 (UDF997.drop 751) (LDF997.drop 751) (ADF997.drop 751) 751 250 XDF997_2) := by
  unfold XDF997_3 XDF997_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_4 : Q.Le XDF997_4 (LwS gDF997 (UDF997.drop 1001) (LDF997.drop 1001) (ADF997.drop 1001) 1001 250 XDF997_3) := by
  unfold XDF997_4 XDF997_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_5 : Q.Le XDF997_5 (LwS gDF997 (UDF997.drop 1251) (LDF997.drop 1251) (ADF997.drop 1251) 1251 250 XDF997_4) := by
  unfold XDF997_5 XDF997_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_6 : Q.Le XDF997_6 (LwS gDF997 (UDF997.drop 1501) (LDF997.drop 1501) (ADF997.drop 1501) 1501 250 XDF997_5) := by
  unfold XDF997_6 XDF997_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_7 : Q.Le XDF997_7 (LwS gDF997 (UDF997.drop 1751) (LDF997.drop 1751) (ADF997.drop 1751) 1751 250 XDF997_6) := by
  unfold XDF997_7 XDF997_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_8 : Q.Le XDF997_8 (LwS gDF997 (UDF997.drop 2001) (LDF997.drop 2001) (ADF997.drop 2001) 2001 250 XDF997_7) := by
  unfold XDF997_8 XDF997_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_9 : Q.Le XDF997_9 (LwS gDF997 (UDF997.drop 2251) (LDF997.drop 2251) (ADF997.drop 2251) 2251 250 XDF997_8) := by
  unfold XDF997_9 XDF997_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF997_10 : Q.Le XDF997_10 (LwS gDF997 (UDF997.drop 2501) (LDF997.drop 2501) (ADF997.drop 2501) 2501 191 XDF997_9) := by
  unfold XDF997_10 XDF997_9; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
