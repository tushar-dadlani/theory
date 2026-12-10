/-
  TDLean.Millennium.BSDCubeDerF881b -- kernel checks `tUDF881_0` … `lwFDF881_5` of `BSDCubeDerF881` (generated; see `BSDCubeDerF881`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF881a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF881_0 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (0 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_1 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (400 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_2 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (800 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_3 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (1200 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_4 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (1600 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_5 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (2000 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_6 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (2400 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_7 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (2800 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_8 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (3200 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_9 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (3600 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_10 : ∀ i, i < 400 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (4000 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF881_11 : ∀ i, i < 177 → PU gDF881 (rr 99862936 137063) 1000000 UDF881 (4400 + i) :=
  chkU_ok gDF881 (rr 99862936 137063) 1000000 UDF881 177 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_0 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (0 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_1 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (400 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_2 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (800 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_3 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (1200 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_4 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (1600 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_5 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (2000 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_6 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (2400 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_7 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (2800 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_8 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (3200 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_9 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (3600 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_10 : ∀ i, i < 400 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (4000 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF881_11 : ∀ i, i < 177 → PL gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 (4400 + i) :=
  chkL_ok gDF881 (rr 99862936 137063) e0DF881 1000000 LDF881 177 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF881_0 : ∀ m, m < 2000 → TbOKF (4 * (-5239087 : ℤ) + 1) trDF881 stDF881 pdDF881 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF881_1 : ∀ i, i < 2000 → TbOKF (4 * (-5239087 : ℤ) + 1) trDF881 stDF881 pdDF881 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF881_2 : ∀ i, i < 578 → TbOKF (4 * (-5239087 : ℤ) + 1) trDF881 stDF881 pdDF881 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF881_0 : Q.Le XDF881_0 (LwE gDF881 UDF881 LDF881 ADF881 250) := by unfold XDF881_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_1 : Q.Le XDF881_1 (LwS gDF881 (UDF881.drop 251) (LDF881.drop 251) (ADF881.drop 251) 251 250 XDF881_0) := by
  unfold XDF881_1 XDF881_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_2 : Q.Le XDF881_2 (LwS gDF881 (UDF881.drop 501) (LDF881.drop 501) (ADF881.drop 501) 501 250 XDF881_1) := by
  unfold XDF881_2 XDF881_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_3 : Q.Le XDF881_3 (LwS gDF881 (UDF881.drop 751) (LDF881.drop 751) (ADF881.drop 751) 751 250 XDF881_2) := by
  unfold XDF881_3 XDF881_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_4 : Q.Le XDF881_4 (LwS gDF881 (UDF881.drop 1001) (LDF881.drop 1001) (ADF881.drop 1001) 1001 250 XDF881_3) := by
  unfold XDF881_4 XDF881_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF881_5 : Q.Le XDF881_5 (LwS gDF881 (UDF881.drop 1251) (LDF881.drop 1251) (ADF881.drop 1251) 1251 250 XDF881_4) := by
  unfold XDF881_5 XDF881_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
