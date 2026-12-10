/-
  TDLean.Millennium.BSDCubeDerF643b -- kernel checks `tUDF643_0` … `lwFDF643_13` of `BSDCubeDerF643` (generated; see `BSDCubeDerF643`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF643a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF643_0 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (0 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_1 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (400 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_2 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (800 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_3 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (1200 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_4 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (1600 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_5 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (2000 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_6 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (2400 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_7 : ∀ i, i < 400 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (2800 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF643_8 : ∀ i, i < 141 → PU gDF643 (rr 99812154 187845) 1000000 UDF643 (3200 + i) :=
  chkU_ok gDF643 (rr 99812154 187845) 1000000 UDF643 141 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_0 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (0 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_1 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (400 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_2 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (800 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_3 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (1200 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_4 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (1600 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_5 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (2000 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_6 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (2400 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_7 : ∀ i, i < 400 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (2800 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF643_8 : ∀ i, i < 141 → PL gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 (3200 + i) :=
  chkL_ok gDF643 (rr 99812154 187845) e0DF643 1000000 LDF643 141 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF643_0 : ∀ m, m < 2000 → TbOKF (4 * (-2790781 : ℤ) + 1) trDF643 stDF643 pdDF643 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF643_1 : ∀ i, i < 1342 → TbOKF (4 * (-2790781 : ℤ) + 1) trDF643 stDF643 pdDF643 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF643_0 : Q.Le XDF643_0 (LwE gDF643 UDF643 LDF643 ADF643 250) := by unfold XDF643_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_1 : Q.Le XDF643_1 (LwS gDF643 (UDF643.drop 251) (LDF643.drop 251) (ADF643.drop 251) 251 250 XDF643_0) := by
  unfold XDF643_1 XDF643_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_2 : Q.Le XDF643_2 (LwS gDF643 (UDF643.drop 501) (LDF643.drop 501) (ADF643.drop 501) 501 250 XDF643_1) := by
  unfold XDF643_2 XDF643_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_3 : Q.Le XDF643_3 (LwS gDF643 (UDF643.drop 751) (LDF643.drop 751) (ADF643.drop 751) 751 250 XDF643_2) := by
  unfold XDF643_3 XDF643_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_4 : Q.Le XDF643_4 (LwS gDF643 (UDF643.drop 1001) (LDF643.drop 1001) (ADF643.drop 1001) 1001 250 XDF643_3) := by
  unfold XDF643_4 XDF643_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_5 : Q.Le XDF643_5 (LwS gDF643 (UDF643.drop 1251) (LDF643.drop 1251) (ADF643.drop 1251) 1251 250 XDF643_4) := by
  unfold XDF643_5 XDF643_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_6 : Q.Le XDF643_6 (LwS gDF643 (UDF643.drop 1501) (LDF643.drop 1501) (ADF643.drop 1501) 1501 250 XDF643_5) := by
  unfold XDF643_6 XDF643_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_7 : Q.Le XDF643_7 (LwS gDF643 (UDF643.drop 1751) (LDF643.drop 1751) (ADF643.drop 1751) 1751 250 XDF643_6) := by
  unfold XDF643_7 XDF643_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_8 : Q.Le XDF643_8 (LwS gDF643 (UDF643.drop 2001) (LDF643.drop 2001) (ADF643.drop 2001) 2001 250 XDF643_7) := by
  unfold XDF643_8 XDF643_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_9 : Q.Le XDF643_9 (LwS gDF643 (UDF643.drop 2251) (LDF643.drop 2251) (ADF643.drop 2251) 2251 250 XDF643_8) := by
  unfold XDF643_9 XDF643_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_10 : Q.Le XDF643_10 (LwS gDF643 (UDF643.drop 2501) (LDF643.drop 2501) (ADF643.drop 2501) 2501 250 XDF643_9) := by
  unfold XDF643_10 XDF643_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_11 : Q.Le XDF643_11 (LwS gDF643 (UDF643.drop 2751) (LDF643.drop 2751) (ADF643.drop 2751) 2751 250 XDF643_10) := by
  unfold XDF643_11 XDF643_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_12 : Q.Le XDF643_12 (LwS gDF643 (UDF643.drop 3001) (LDF643.drop 3001) (ADF643.drop 3001) 3001 250 XDF643_11) := by
  unfold XDF643_12 XDF643_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF643_13 : Q.Le XDF643_13 (LwS gDF643 (UDF643.drop 3251) (LDF643.drop 3251) (ADF643.drop 3251) 3251 91 XDF643_12) := by
  unfold XDF643_13 XDF643_12; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
