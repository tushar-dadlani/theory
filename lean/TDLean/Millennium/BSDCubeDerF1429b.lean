/-
  TDLean.Millennium.BSDCubeDerF1429b -- kernel checks `tUDF1429_0` … `lwFDF1429_5` of `BSDCubeDerF1429` (generated; see `BSDCubeDerF1429`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1429a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1429_0 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (0 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_1 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (400 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_2 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (800 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_3 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (1200 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_4 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (1600 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_5 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (2000 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_6 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (2400 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_7 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (2800 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_8 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (3200 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_9 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (3600 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_10 : ∀ i, i < 400 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (4000 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1429_11 : ∀ i, i < 315 → PU gDF1429 (rr 99853621 146378) 1000000 UDF1429 (4400 + i) :=
  chkU_ok gDF1429 (rr 99853621 146378) 1000000 UDF1429 315 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_0 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (0 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_1 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (400 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_2 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (800 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_3 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (1200 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_4 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (1600 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_5 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (2000 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_6 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (2400 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_7 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (2800 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_8 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (3200 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_9 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (3600 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_10 : ∀ i, i < 400 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (4000 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1429_11 : ∀ i, i < 315 → PL gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 (4400 + i) :=
  chkL_ok gDF1429 (rr 99853621 146378) e0DF1429 1000000 LDF1429 315 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1429_0 : ∀ m, m < 2000 → TbOKF (4 * (-13783777 : ℤ) + 1) trDF1429 stDF1429 pdDF1429 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1429_1 : ∀ i, i < 2000 → TbOKF (4 * (-13783777 : ℤ) + 1) trDF1429 stDF1429 pdDF1429 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1429_2 : ∀ i, i < 716 → TbOKF (4 * (-13783777 : ℤ) + 1) trDF1429 stDF1429 pdDF1429 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1429_0 : Q.Le XDF1429_0 (LwE gDF1429 UDF1429 LDF1429 ADF1429 250) := by unfold XDF1429_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_1 : Q.Le XDF1429_1 (LwS gDF1429 (UDF1429.drop 251) (LDF1429.drop 251) (ADF1429.drop 251) 251 250 XDF1429_0) := by
  unfold XDF1429_1 XDF1429_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_2 : Q.Le XDF1429_2 (LwS gDF1429 (UDF1429.drop 501) (LDF1429.drop 501) (ADF1429.drop 501) 501 250 XDF1429_1) := by
  unfold XDF1429_2 XDF1429_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_3 : Q.Le XDF1429_3 (LwS gDF1429 (UDF1429.drop 751) (LDF1429.drop 751) (ADF1429.drop 751) 751 250 XDF1429_2) := by
  unfold XDF1429_3 XDF1429_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_4 : Q.Le XDF1429_4 (LwS gDF1429 (UDF1429.drop 1001) (LDF1429.drop 1001) (ADF1429.drop 1001) 1001 250 XDF1429_3) := by
  unfold XDF1429_4 XDF1429_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1429_5 : Q.Le XDF1429_5 (LwS gDF1429 (UDF1429.drop 1251) (LDF1429.drop 1251) (ADF1429.drop 1251) 1251 250 XDF1429_4) := by
  unfold XDF1429_5 XDF1429_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
