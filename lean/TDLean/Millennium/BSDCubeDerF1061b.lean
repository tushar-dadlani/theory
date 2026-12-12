/-
  TDLean.Millennium.BSDCubeDerF1061b -- kernel checks `tUDF1061_0` … `lwFDF1061_5` of `BSDCubeDerF1061` (generated; see `BSDCubeDerF1061`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1061a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1061_0 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (0 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_1 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (400 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_2 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (800 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_3 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (1200 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_4 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (1600 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_5 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (2000 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_6 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (2400 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_7 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (2800 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_8 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (3200 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_9 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (3600 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_10 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (4000 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_11 : ∀ i, i < 400 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (4400 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1061_12 : ∀ i, i < 161 → PU gDF1061 (rr 99886119 113880) 1000000 UDF1061 (4800 + i) :=
  chkU_ok gDF1061 (rr 99886119 113880) 1000000 UDF1061 161 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_0 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (0 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_1 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (400 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_2 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (800 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_3 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (1200 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_4 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (1600 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_5 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (2000 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_6 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (2400 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_7 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (2800 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_8 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (3200 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_9 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (3600 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_10 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (4000 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_11 : ∀ i, i < 400 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (4400 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1061_12 : ∀ i, i < 161 → PL gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 (4800 + i) :=
  chkL_ok gDF1061 (rr 99886119 113880) e0DF1061 1000000 LDF1061 161 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1061_0 : ∀ m, m < 2000 → TbOKF (4 * (-7598617 : ℤ) + 1) trDF1061 stDF1061 pdDF1061 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1061_1 : ∀ i, i < 2000 → TbOKF (4 * (-7598617 : ℤ) + 1) trDF1061 stDF1061 pdDF1061 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1061_2 : ∀ i, i < 962 → TbOKF (4 * (-7598617 : ℤ) + 1) trDF1061 stDF1061 pdDF1061 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1061_0 : Q.Le XDF1061_0 (LwE gDF1061 UDF1061 LDF1061 ADF1061 250) := by unfold XDF1061_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_1 : Q.Le XDF1061_1 (LwS gDF1061 (UDF1061.drop 251) (LDF1061.drop 251) (ADF1061.drop 251) 251 250 XDF1061_0) := by
  unfold XDF1061_1 XDF1061_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_2 : Q.Le XDF1061_2 (LwS gDF1061 (UDF1061.drop 501) (LDF1061.drop 501) (ADF1061.drop 501) 501 250 XDF1061_1) := by
  unfold XDF1061_2 XDF1061_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_3 : Q.Le XDF1061_3 (LwS gDF1061 (UDF1061.drop 751) (LDF1061.drop 751) (ADF1061.drop 751) 751 250 XDF1061_2) := by
  unfold XDF1061_3 XDF1061_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_4 : Q.Le XDF1061_4 (LwS gDF1061 (UDF1061.drop 1001) (LDF1061.drop 1001) (ADF1061.drop 1001) 1001 250 XDF1061_3) := by
  unfold XDF1061_4 XDF1061_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1061_5 : Q.Le XDF1061_5 (LwS gDF1061 (UDF1061.drop 1251) (LDF1061.drop 1251) (ADF1061.drop 1251) 1251 250 XDF1061_4) := by
  unfold XDF1061_5 XDF1061_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
