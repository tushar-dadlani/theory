/-
  TDLean.Millennium.BSDCubeDerF823b -- kernel checks `tUDF823_0` … `lwFDF823_5` of `BSDCubeDerF823` (generated; see `BSDCubeDerF823`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF823a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF823_0 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (0 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_1 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (400 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_2 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (800 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_3 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (1200 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_4 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (1600 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_5 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (2000 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_6 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (2400 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_7 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (2800 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_8 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (3200 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_9 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (3600 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_10 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (4000 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_11 : ∀ i, i < 400 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (4400 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF823_12 : ∀ i, i < 331 → PU gDF823 (rr 99853288 146711) 1000000 UDF823 (4800 + i) :=
  chkU_ok gDF823 (rr 99853288 146711) 1000000 UDF823 331 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_0 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (0 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_1 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (400 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_2 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (800 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_3 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (1200 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_4 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (1600 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_5 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (2000 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_6 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (2400 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_7 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (2800 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_8 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (3200 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_9 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (3600 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_10 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (4000 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_11 : ∀ i, i < 400 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (4400 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF823_12 : ∀ i, i < 331 → PL gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 (4800 + i) :=
  chkL_ok gDF823 (rr 99853288 146711) e0DF823 1000000 LDF823 331 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF823_0 : ∀ m, m < 2000 → TbOKF (4 * (-4571971 : ℤ) + 1) trDF823 stDF823 pdDF823 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF823_1 : ∀ i, i < 2000 → TbOKF (4 * (-4571971 : ℤ) + 1) trDF823 stDF823 pdDF823 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF823_2 : ∀ i, i < 1132 → TbOKF (4 * (-4571971 : ℤ) + 1) trDF823 stDF823 pdDF823 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF823_0 : Q.Le XDF823_0 (LwE gDF823 UDF823 LDF823 ADF823 250) := by unfold XDF823_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_1 : Q.Le XDF823_1 (LwS gDF823 (UDF823.drop 251) (LDF823.drop 251) (ADF823.drop 251) 251 250 XDF823_0) := by
  unfold XDF823_1 XDF823_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_2 : Q.Le XDF823_2 (LwS gDF823 (UDF823.drop 501) (LDF823.drop 501) (ADF823.drop 501) 501 250 XDF823_1) := by
  unfold XDF823_2 XDF823_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_3 : Q.Le XDF823_3 (LwS gDF823 (UDF823.drop 751) (LDF823.drop 751) (ADF823.drop 751) 751 250 XDF823_2) := by
  unfold XDF823_3 XDF823_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_4 : Q.Le XDF823_4 (LwS gDF823 (UDF823.drop 1001) (LDF823.drop 1001) (ADF823.drop 1001) 1001 250 XDF823_3) := by
  unfold XDF823_4 XDF823_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF823_5 : Q.Le XDF823_5 (LwS gDF823 (UDF823.drop 1251) (LDF823.drop 1251) (ADF823.drop 1251) 1251 250 XDF823_4) := by
  unfold XDF823_5 XDF823_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
