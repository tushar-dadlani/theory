/-
  TDLean.Millennium.BSDCubeDerF647b -- kernel checks `tUDF647_0` … `lwFDF647_12` of `BSDCubeDerF647` (generated; see `BSDCubeDerF647`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF647a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF647_0 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (0 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_1 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (400 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_2 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (800 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_3 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (1200 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_4 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (1600 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_5 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (2000 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_6 : ∀ i, i < 400 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (2400 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF647_7 : ∀ i, i < 225 → PU gDF647 (rr 99813373 186626) 1000000 UDF647 (2800 + i) :=
  chkU_ok gDF647 (rr 99813373 186626) 1000000 UDF647 225 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_0 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (0 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_1 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (400 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_2 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (800 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_3 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (1200 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_4 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (1600 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_5 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (2000 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_6 : ∀ i, i < 400 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (2400 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF647_7 : ∀ i, i < 225 → PL gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 (2800 + i) :=
  chkL_ok gDF647 (rr 99813373 186626) e0DF647 1000000 LDF647 225 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF647_0 : ∀ m, m < 2000 → TbOKF (4 * (-2825611 : ℤ) + 1) trDF647 stDF647 pdDF647 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF647_1 : ∀ i, i < 1026 → TbOKF (4 * (-2825611 : ℤ) + 1) trDF647 stDF647 pdDF647 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF647_0 : Q.Le XDF647_0 (LwE gDF647 UDF647 LDF647 ADF647 250) := by unfold XDF647_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_1 : Q.Le XDF647_1 (LwS gDF647 (UDF647.drop 251) (LDF647.drop 251) (ADF647.drop 251) 251 250 XDF647_0) := by
  unfold XDF647_1 XDF647_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_2 : Q.Le XDF647_2 (LwS gDF647 (UDF647.drop 501) (LDF647.drop 501) (ADF647.drop 501) 501 250 XDF647_1) := by
  unfold XDF647_2 XDF647_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_3 : Q.Le XDF647_3 (LwS gDF647 (UDF647.drop 751) (LDF647.drop 751) (ADF647.drop 751) 751 250 XDF647_2) := by
  unfold XDF647_3 XDF647_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_4 : Q.Le XDF647_4 (LwS gDF647 (UDF647.drop 1001) (LDF647.drop 1001) (ADF647.drop 1001) 1001 250 XDF647_3) := by
  unfold XDF647_4 XDF647_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_5 : Q.Le XDF647_5 (LwS gDF647 (UDF647.drop 1251) (LDF647.drop 1251) (ADF647.drop 1251) 1251 250 XDF647_4) := by
  unfold XDF647_5 XDF647_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_6 : Q.Le XDF647_6 (LwS gDF647 (UDF647.drop 1501) (LDF647.drop 1501) (ADF647.drop 1501) 1501 250 XDF647_5) := by
  unfold XDF647_6 XDF647_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_7 : Q.Le XDF647_7 (LwS gDF647 (UDF647.drop 1751) (LDF647.drop 1751) (ADF647.drop 1751) 1751 250 XDF647_6) := by
  unfold XDF647_7 XDF647_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_8 : Q.Le XDF647_8 (LwS gDF647 (UDF647.drop 2001) (LDF647.drop 2001) (ADF647.drop 2001) 2001 250 XDF647_7) := by
  unfold XDF647_8 XDF647_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_9 : Q.Le XDF647_9 (LwS gDF647 (UDF647.drop 2251) (LDF647.drop 2251) (ADF647.drop 2251) 2251 250 XDF647_8) := by
  unfold XDF647_9 XDF647_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_10 : Q.Le XDF647_10 (LwS gDF647 (UDF647.drop 2501) (LDF647.drop 2501) (ADF647.drop 2501) 2501 250 XDF647_9) := by
  unfold XDF647_10 XDF647_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_11 : Q.Le XDF647_11 (LwS gDF647 (UDF647.drop 2751) (LDF647.drop 2751) (ADF647.drop 2751) 2751 250 XDF647_10) := by
  unfold XDF647_11 XDF647_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF647_12 : Q.Le XDF647_12 (LwS gDF647 (UDF647.drop 3001) (LDF647.drop 3001) (ADF647.drop 3001) 3001 25 XDF647_11) := by
  unfold XDF647_12 XDF647_11; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
