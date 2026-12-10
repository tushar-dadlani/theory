/-
  TDLean.Millennium.BSDCubeDerF1093b -- kernel checks `tUDF1093_0` … `lwFDF1093_6` of `BSDCubeDerF1093` (generated; see `BSDCubeDerF1093`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1093a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1093_0 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (0 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_1 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (400 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_2 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (800 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_3 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (1200 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_4 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (1600 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_5 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (2000 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_6 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (2400 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_7 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (2800 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_8 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (3200 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_9 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (3600 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_10 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (4000 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_11 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (4400 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_12 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (4800 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_13 : ∀ i, i < 400 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (5200 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1093_14 : ∀ i, i < 79 → PU gDF1093 (rr 99889447 110552) 1000000 UDF1093 (5600 + i) :=
  chkU_ok gDF1093 (rr 99889447 110552) 1000000 UDF1093 79 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_0 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (0 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_1 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (400 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_2 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (800 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_3 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (1200 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_4 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (1600 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_5 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (2000 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_6 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (2400 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_7 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (2800 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_8 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (3200 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_9 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (3600 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_10 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (4000 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_11 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (4400 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_12 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (4800 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_13 : ∀ i, i < 400 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (5200 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1093_14 : ∀ i, i < 79 → PL gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 (5600 + i) :=
  chkL_ok gDF1093 (rr 99889447 110552) e0DF1093 1000000 LDF1093 79 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1093_0 : ∀ m, m < 2000 → TbOKF (4 * (-8063881 : ℤ) + 1) trDF1093 stDF1093 pdDF1093 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1093_1 : ∀ i, i < 2000 → TbOKF (4 * (-8063881 : ℤ) + 1) trDF1093 stDF1093 pdDF1093 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1093_2 : ∀ i, i < 1680 → TbOKF (4 * (-8063881 : ℤ) + 1) trDF1093 stDF1093 pdDF1093 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1093_0 : Q.Le XDF1093_0 (LwE gDF1093 UDF1093 LDF1093 ADF1093 250) := by unfold XDF1093_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_1 : Q.Le XDF1093_1 (LwS gDF1093 (UDF1093.drop 251) (LDF1093.drop 251) (ADF1093.drop 251) 251 250 XDF1093_0) := by
  unfold XDF1093_1 XDF1093_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_2 : Q.Le XDF1093_2 (LwS gDF1093 (UDF1093.drop 501) (LDF1093.drop 501) (ADF1093.drop 501) 501 250 XDF1093_1) := by
  unfold XDF1093_2 XDF1093_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_3 : Q.Le XDF1093_3 (LwS gDF1093 (UDF1093.drop 751) (LDF1093.drop 751) (ADF1093.drop 751) 751 250 XDF1093_2) := by
  unfold XDF1093_3 XDF1093_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_4 : Q.Le XDF1093_4 (LwS gDF1093 (UDF1093.drop 1001) (LDF1093.drop 1001) (ADF1093.drop 1001) 1001 250 XDF1093_3) := by
  unfold XDF1093_4 XDF1093_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_5 : Q.Le XDF1093_5 (LwS gDF1093 (UDF1093.drop 1251) (LDF1093.drop 1251) (ADF1093.drop 1251) 1251 250 XDF1093_4) := by
  unfold XDF1093_5 XDF1093_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1093_6 : Q.Le XDF1093_6 (LwS gDF1093 (UDF1093.drop 1501) (LDF1093.drop 1501) (ADF1093.drop 1501) 1501 250 XDF1093_5) := by
  unfold XDF1093_6 XDF1093_5; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
