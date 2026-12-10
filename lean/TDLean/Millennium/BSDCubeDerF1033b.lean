/-
  TDLean.Millennium.BSDCubeDerF1033b -- kernel checks `tUDF1033_0` … `lwFDF1033_12` of `BSDCubeDerF1033` (generated; see `BSDCubeDerF1033`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1033a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1033_0 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (0 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_1 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (400 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_2 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (800 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_3 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (1200 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_4 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (1600 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_5 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (2000 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_6 : ∀ i, i < 400 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (2400 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1033_7 : ∀ i, i < 298 → PU gDF1033 (rr 99797522 202477) 1000000 UDF1033 (2800 + i) :=
  chkU_ok gDF1033 (rr 99797522 202477) 1000000 UDF1033 298 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_0 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (0 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_1 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (400 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_2 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (800 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_3 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (1200 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_4 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (1600 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_5 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (2000 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_6 : ∀ i, i < 400 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (2400 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1033_7 : ∀ i, i < 298 → PL gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 (2800 + i) :=
  chkL_ok gDF1033 (rr 99797522 202477) e0DF1033 1000000 LDF1033 298 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1033_0 : ∀ m, m < 2000 → TbOKF (4 * (-7202851 : ℤ) + 1) trDF1033 stDF1033 pdDF1033 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1033_1 : ∀ i, i < 1099 → TbOKF (4 * (-7202851 : ℤ) + 1) trDF1033 stDF1033 pdDF1033 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1033_0 : Q.Le XDF1033_0 (LwE gDF1033 UDF1033 LDF1033 ADF1033 250) := by unfold XDF1033_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_1 : Q.Le XDF1033_1 (LwS gDF1033 (UDF1033.drop 251) (LDF1033.drop 251) (ADF1033.drop 251) 251 250 XDF1033_0) := by
  unfold XDF1033_1 XDF1033_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_2 : Q.Le XDF1033_2 (LwS gDF1033 (UDF1033.drop 501) (LDF1033.drop 501) (ADF1033.drop 501) 501 250 XDF1033_1) := by
  unfold XDF1033_2 XDF1033_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_3 : Q.Le XDF1033_3 (LwS gDF1033 (UDF1033.drop 751) (LDF1033.drop 751) (ADF1033.drop 751) 751 250 XDF1033_2) := by
  unfold XDF1033_3 XDF1033_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_4 : Q.Le XDF1033_4 (LwS gDF1033 (UDF1033.drop 1001) (LDF1033.drop 1001) (ADF1033.drop 1001) 1001 250 XDF1033_3) := by
  unfold XDF1033_4 XDF1033_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_5 : Q.Le XDF1033_5 (LwS gDF1033 (UDF1033.drop 1251) (LDF1033.drop 1251) (ADF1033.drop 1251) 1251 250 XDF1033_4) := by
  unfold XDF1033_5 XDF1033_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_6 : Q.Le XDF1033_6 (LwS gDF1033 (UDF1033.drop 1501) (LDF1033.drop 1501) (ADF1033.drop 1501) 1501 250 XDF1033_5) := by
  unfold XDF1033_6 XDF1033_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_7 : Q.Le XDF1033_7 (LwS gDF1033 (UDF1033.drop 1751) (LDF1033.drop 1751) (ADF1033.drop 1751) 1751 250 XDF1033_6) := by
  unfold XDF1033_7 XDF1033_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_8 : Q.Le XDF1033_8 (LwS gDF1033 (UDF1033.drop 2001) (LDF1033.drop 2001) (ADF1033.drop 2001) 2001 250 XDF1033_7) := by
  unfold XDF1033_8 XDF1033_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_9 : Q.Le XDF1033_9 (LwS gDF1033 (UDF1033.drop 2251) (LDF1033.drop 2251) (ADF1033.drop 2251) 2251 250 XDF1033_8) := by
  unfold XDF1033_9 XDF1033_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_10 : Q.Le XDF1033_10 (LwS gDF1033 (UDF1033.drop 2501) (LDF1033.drop 2501) (ADF1033.drop 2501) 2501 250 XDF1033_9) := by
  unfold XDF1033_10 XDF1033_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_11 : Q.Le XDF1033_11 (LwS gDF1033 (UDF1033.drop 2751) (LDF1033.drop 2751) (ADF1033.drop 2751) 2751 250 XDF1033_10) := by
  unfold XDF1033_11 XDF1033_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1033_12 : Q.Le XDF1033_12 (LwS gDF1033 (UDF1033.drop 3001) (LDF1033.drop 3001) (ADF1033.drop 3001) 3001 98 XDF1033_11) := by
  unfold XDF1033_12 XDF1033_11; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
