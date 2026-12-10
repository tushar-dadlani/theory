/-
  TDLean.Millennium.BSDCubeDerF691b -- kernel checks `tUDF691_0` … `lwFDF691_9` of `BSDCubeDerF691` (generated; see `BSDCubeDerF691`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF691a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF691_0 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (0 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_1 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (400 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_2 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (800 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_3 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (1200 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_4 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (1600 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_5 : ∀ i, i < 400 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (2000 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF691_6 : ∀ i, i < 87 → PU gDF691 (rr 99697488 302511) 1000000 UDF691 (2400 + i) :=
  chkU_ok gDF691 (rr 99697488 302511) 1000000 UDF691 87 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_0 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (0 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_1 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (400 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_2 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (800 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_3 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (1200 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_4 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (1600 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_5 : ∀ i, i < 400 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (2000 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF691_6 : ∀ i, i < 87 → PL gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 (2400 + i) :=
  chkL_ok gDF691 (rr 99697488 302511) e0DF691 1000000 LDF691 87 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF691_0 : ∀ m, m < 2000 → TbOKF (4 * (-3222997 : ℤ) + 1) trDF691 stDF691 pdDF691 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF691_1 : ∀ i, i < 488 → TbOKF (4 * (-3222997 : ℤ) + 1) trDF691 stDF691 pdDF691 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF691_0 : Q.Le XDF691_0 (LwE gDF691 UDF691 LDF691 ADF691 250) := by unfold XDF691_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_1 : Q.Le XDF691_1 (LwS gDF691 (UDF691.drop 251) (LDF691.drop 251) (ADF691.drop 251) 251 250 XDF691_0) := by
  unfold XDF691_1 XDF691_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_2 : Q.Le XDF691_2 (LwS gDF691 (UDF691.drop 501) (LDF691.drop 501) (ADF691.drop 501) 501 250 XDF691_1) := by
  unfold XDF691_2 XDF691_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_3 : Q.Le XDF691_3 (LwS gDF691 (UDF691.drop 751) (LDF691.drop 751) (ADF691.drop 751) 751 250 XDF691_2) := by
  unfold XDF691_3 XDF691_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_4 : Q.Le XDF691_4 (LwS gDF691 (UDF691.drop 1001) (LDF691.drop 1001) (ADF691.drop 1001) 1001 250 XDF691_3) := by
  unfold XDF691_4 XDF691_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_5 : Q.Le XDF691_5 (LwS gDF691 (UDF691.drop 1251) (LDF691.drop 1251) (ADF691.drop 1251) 1251 250 XDF691_4) := by
  unfold XDF691_5 XDF691_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_6 : Q.Le XDF691_6 (LwS gDF691 (UDF691.drop 1501) (LDF691.drop 1501) (ADF691.drop 1501) 1501 250 XDF691_5) := by
  unfold XDF691_6 XDF691_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_7 : Q.Le XDF691_7 (LwS gDF691 (UDF691.drop 1751) (LDF691.drop 1751) (ADF691.drop 1751) 1751 250 XDF691_6) := by
  unfold XDF691_7 XDF691_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_8 : Q.Le XDF691_8 (LwS gDF691 (UDF691.drop 2001) (LDF691.drop 2001) (ADF691.drop 2001) 2001 250 XDF691_7) := by
  unfold XDF691_8 XDF691_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF691_9 : Q.Le XDF691_9 (LwS gDF691 (UDF691.drop 2251) (LDF691.drop 2251) (ADF691.drop 2251) 2251 237 XDF691_8) := by
  unfold XDF691_9 XDF691_8; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
