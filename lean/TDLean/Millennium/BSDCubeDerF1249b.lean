/-
  TDLean.Millennium.BSDCubeDerF1249b -- kernel checks `tUDF1249_0` … `lwFDF1249_13` of `BSDCubeDerF1249` (generated; see `BSDCubeDerF1249`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1249a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1249_0 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (0 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_1 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (400 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_2 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (800 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_3 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (1200 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_4 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (1600 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_5 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (2000 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_6 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (2400 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_7 : ∀ i, i < 400 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (2800 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1249_8 : ∀ i, i < 172 → PU gDF1249 (rr 99832552 167447) 1000000 UDF1249 (3200 + i) :=
  chkU_ok gDF1249 (rr 99832552 167447) 1000000 UDF1249 172 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_0 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (0 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_1 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (400 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_2 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (800 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_3 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (1200 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_4 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (1600 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_5 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (2000 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_6 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (2400 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_7 : ∀ i, i < 400 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (2800 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1249_8 : ∀ i, i < 172 → PL gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 (3200 + i) :=
  chkL_ok gDF1249 (rr 99832552 167447) e0DF1249 1000000 LDF1249 172 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1249_0 : ∀ m, m < 2000 → TbOKF (4 * (-10530007 : ℤ) + 1) trDF1249 stDF1249 pdDF1249 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1249_1 : ∀ i, i < 1373 → TbOKF (4 * (-10530007 : ℤ) + 1) trDF1249 stDF1249 pdDF1249 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1249_0 : Q.Le XDF1249_0 (LwE gDF1249 UDF1249 LDF1249 ADF1249 250) := by unfold XDF1249_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_1 : Q.Le XDF1249_1 (LwS gDF1249 (UDF1249.drop 251) (LDF1249.drop 251) (ADF1249.drop 251) 251 250 XDF1249_0) := by
  unfold XDF1249_1 XDF1249_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_2 : Q.Le XDF1249_2 (LwS gDF1249 (UDF1249.drop 501) (LDF1249.drop 501) (ADF1249.drop 501) 501 250 XDF1249_1) := by
  unfold XDF1249_2 XDF1249_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_3 : Q.Le XDF1249_3 (LwS gDF1249 (UDF1249.drop 751) (LDF1249.drop 751) (ADF1249.drop 751) 751 250 XDF1249_2) := by
  unfold XDF1249_3 XDF1249_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_4 : Q.Le XDF1249_4 (LwS gDF1249 (UDF1249.drop 1001) (LDF1249.drop 1001) (ADF1249.drop 1001) 1001 250 XDF1249_3) := by
  unfold XDF1249_4 XDF1249_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_5 : Q.Le XDF1249_5 (LwS gDF1249 (UDF1249.drop 1251) (LDF1249.drop 1251) (ADF1249.drop 1251) 1251 250 XDF1249_4) := by
  unfold XDF1249_5 XDF1249_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_6 : Q.Le XDF1249_6 (LwS gDF1249 (UDF1249.drop 1501) (LDF1249.drop 1501) (ADF1249.drop 1501) 1501 250 XDF1249_5) := by
  unfold XDF1249_6 XDF1249_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_7 : Q.Le XDF1249_7 (LwS gDF1249 (UDF1249.drop 1751) (LDF1249.drop 1751) (ADF1249.drop 1751) 1751 250 XDF1249_6) := by
  unfold XDF1249_7 XDF1249_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_8 : Q.Le XDF1249_8 (LwS gDF1249 (UDF1249.drop 2001) (LDF1249.drop 2001) (ADF1249.drop 2001) 2001 250 XDF1249_7) := by
  unfold XDF1249_8 XDF1249_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_9 : Q.Le XDF1249_9 (LwS gDF1249 (UDF1249.drop 2251) (LDF1249.drop 2251) (ADF1249.drop 2251) 2251 250 XDF1249_8) := by
  unfold XDF1249_9 XDF1249_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_10 : Q.Le XDF1249_10 (LwS gDF1249 (UDF1249.drop 2501) (LDF1249.drop 2501) (ADF1249.drop 2501) 2501 250 XDF1249_9) := by
  unfold XDF1249_10 XDF1249_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_11 : Q.Le XDF1249_11 (LwS gDF1249 (UDF1249.drop 2751) (LDF1249.drop 2751) (ADF1249.drop 2751) 2751 250 XDF1249_10) := by
  unfold XDF1249_11 XDF1249_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_12 : Q.Le XDF1249_12 (LwS gDF1249 (UDF1249.drop 3001) (LDF1249.drop 3001) (ADF1249.drop 3001) 3001 250 XDF1249_11) := by
  unfold XDF1249_12 XDF1249_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1249_13 : Q.Le XDF1249_13 (LwS gDF1249 (UDF1249.drop 3251) (LDF1249.drop 3251) (ADF1249.drop 3251) 3251 122 XDF1249_12) := by
  unfold XDF1249_13 XDF1249_12; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
