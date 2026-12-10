/-
  TDLean.Millennium.BSDCubeDerF593b -- kernel checks `tUDF593_0` … `lwFDF593_12` of `BSDCubeDerF593` (generated; see `BSDCubeDerF593`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF593a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF593_0 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (0 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_1 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (400 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_2 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (800 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_3 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (1200 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_4 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (1600 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_5 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (2000 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_6 : ∀ i, i < 400 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (2400 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF593_7 : ∀ i, i < 281 → PU gDF593 (rr 99796414 203585) 1000000 UDF593 (2800 + i) :=
  chkU_ok gDF593 (rr 99796414 203585) 1000000 UDF593 281 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_0 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (0 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_1 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (400 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_2 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (800 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_3 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (1200 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_4 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (1600 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_5 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (2000 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_6 : ∀ i, i < 400 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (2400 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF593_7 : ∀ i, i < 281 → PL gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 (2800 + i) :=
  chkL_ok gDF593 (rr 99796414 203585) e0DF593 1000000 LDF593 281 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF593_0 : ∀ m, m < 2000 → TbOKF (4 * (-2373631 : ℤ) + 1) trDF593 stDF593 pdDF593 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF593_1 : ∀ i, i < 1082 → TbOKF (4 * (-2373631 : ℤ) + 1) trDF593 stDF593 pdDF593 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF593_0 : Q.Le XDF593_0 (LwE gDF593 UDF593 LDF593 ADF593 250) := by unfold XDF593_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_1 : Q.Le XDF593_1 (LwS gDF593 (UDF593.drop 251) (LDF593.drop 251) (ADF593.drop 251) 251 250 XDF593_0) := by
  unfold XDF593_1 XDF593_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_2 : Q.Le XDF593_2 (LwS gDF593 (UDF593.drop 501) (LDF593.drop 501) (ADF593.drop 501) 501 250 XDF593_1) := by
  unfold XDF593_2 XDF593_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_3 : Q.Le XDF593_3 (LwS gDF593 (UDF593.drop 751) (LDF593.drop 751) (ADF593.drop 751) 751 250 XDF593_2) := by
  unfold XDF593_3 XDF593_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_4 : Q.Le XDF593_4 (LwS gDF593 (UDF593.drop 1001) (LDF593.drop 1001) (ADF593.drop 1001) 1001 250 XDF593_3) := by
  unfold XDF593_4 XDF593_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_5 : Q.Le XDF593_5 (LwS gDF593 (UDF593.drop 1251) (LDF593.drop 1251) (ADF593.drop 1251) 1251 250 XDF593_4) := by
  unfold XDF593_5 XDF593_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_6 : Q.Le XDF593_6 (LwS gDF593 (UDF593.drop 1501) (LDF593.drop 1501) (ADF593.drop 1501) 1501 250 XDF593_5) := by
  unfold XDF593_6 XDF593_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_7 : Q.Le XDF593_7 (LwS gDF593 (UDF593.drop 1751) (LDF593.drop 1751) (ADF593.drop 1751) 1751 250 XDF593_6) := by
  unfold XDF593_7 XDF593_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_8 : Q.Le XDF593_8 (LwS gDF593 (UDF593.drop 2001) (LDF593.drop 2001) (ADF593.drop 2001) 2001 250 XDF593_7) := by
  unfold XDF593_8 XDF593_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_9 : Q.Le XDF593_9 (LwS gDF593 (UDF593.drop 2251) (LDF593.drop 2251) (ADF593.drop 2251) 2251 250 XDF593_8) := by
  unfold XDF593_9 XDF593_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_10 : Q.Le XDF593_10 (LwS gDF593 (UDF593.drop 2501) (LDF593.drop 2501) (ADF593.drop 2501) 2501 250 XDF593_9) := by
  unfold XDF593_10 XDF593_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_11 : Q.Le XDF593_11 (LwS gDF593 (UDF593.drop 2751) (LDF593.drop 2751) (ADF593.drop 2751) 2751 250 XDF593_10) := by
  unfold XDF593_11 XDF593_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF593_12 : Q.Le XDF593_12 (LwS gDF593 (UDF593.drop 3001) (LDF593.drop 3001) (ADF593.drop 3001) 3001 81 XDF593_11) := by
  unfold XDF593_12 XDF593_11; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
