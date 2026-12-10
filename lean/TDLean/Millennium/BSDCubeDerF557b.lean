/-
  TDLean.Millennium.BSDCubeDerF557b -- kernel checks `tUDF557_0` … `lwFDF557_10` of `BSDCubeDerF557` (generated; see `BSDCubeDerF557`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF557a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF557_0 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (0 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_1 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (400 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_2 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (800 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_3 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (1200 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_4 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (1600 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_5 : ∀ i, i < 400 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (2000 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF557_6 : ∀ i, i < 204 → PU gDF557 (rr 99783226 216773) 1000000 UDF557 (2400 + i) :=
  chkU_ok gDF557 (rr 99783226 216773) 1000000 UDF557 204 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_0 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (0 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_1 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (400 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_2 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (800 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_3 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (1200 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_4 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (1600 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_5 : ∀ i, i < 400 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (2000 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF557_6 : ∀ i, i < 204 → PL gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 (2400 + i) :=
  chkL_ok gDF557 (rr 99783226 216773) e0DF557 1000000 LDF557 204 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF557_0 : ∀ m, m < 2000 → TbOKF (4 * (-2094181 : ℤ) + 1) trDF557 stDF557 pdDF557 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF557_1 : ∀ i, i < 605 → TbOKF (4 * (-2094181 : ℤ) + 1) trDF557 stDF557 pdDF557 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF557_0 : Q.Le XDF557_0 (LwE gDF557 UDF557 LDF557 ADF557 250) := by unfold XDF557_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_1 : Q.Le XDF557_1 (LwS gDF557 (UDF557.drop 251) (LDF557.drop 251) (ADF557.drop 251) 251 250 XDF557_0) := by
  unfold XDF557_1 XDF557_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_2 : Q.Le XDF557_2 (LwS gDF557 (UDF557.drop 501) (LDF557.drop 501) (ADF557.drop 501) 501 250 XDF557_1) := by
  unfold XDF557_2 XDF557_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_3 : Q.Le XDF557_3 (LwS gDF557 (UDF557.drop 751) (LDF557.drop 751) (ADF557.drop 751) 751 250 XDF557_2) := by
  unfold XDF557_3 XDF557_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_4 : Q.Le XDF557_4 (LwS gDF557 (UDF557.drop 1001) (LDF557.drop 1001) (ADF557.drop 1001) 1001 250 XDF557_3) := by
  unfold XDF557_4 XDF557_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_5 : Q.Le XDF557_5 (LwS gDF557 (UDF557.drop 1251) (LDF557.drop 1251) (ADF557.drop 1251) 1251 250 XDF557_4) := by
  unfold XDF557_5 XDF557_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_6 : Q.Le XDF557_6 (LwS gDF557 (UDF557.drop 1501) (LDF557.drop 1501) (ADF557.drop 1501) 1501 250 XDF557_5) := by
  unfold XDF557_6 XDF557_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_7 : Q.Le XDF557_7 (LwS gDF557 (UDF557.drop 1751) (LDF557.drop 1751) (ADF557.drop 1751) 1751 250 XDF557_6) := by
  unfold XDF557_7 XDF557_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_8 : Q.Le XDF557_8 (LwS gDF557 (UDF557.drop 2001) (LDF557.drop 2001) (ADF557.drop 2001) 2001 250 XDF557_7) := by
  unfold XDF557_8 XDF557_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_9 : Q.Le XDF557_9 (LwS gDF557 (UDF557.drop 2251) (LDF557.drop 2251) (ADF557.drop 2251) 2251 250 XDF557_8) := by
  unfold XDF557_9 XDF557_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF557_10 : Q.Le XDF557_10 (LwS gDF557 (UDF557.drop 2501) (LDF557.drop 2501) (ADF557.drop 2501) 2501 104 XDF557_9) := by
  unfold XDF557_10 XDF557_9; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
