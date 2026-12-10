/-
  TDLean.Millennium.BSDCubeDerF809b -- kernel checks `tUDF809_0` … `lwFDF809_4` of `BSDCubeDerF809` (generated; see `BSDCubeDerF809`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF809a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF809_0 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (0 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_1 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (400 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_2 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (800 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_3 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (1200 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_4 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (1600 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_5 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (2000 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_6 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (2400 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_7 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (2800 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_8 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (3200 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_9 : ∀ i, i < 400 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (3600 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF809_10 : ∀ i, i < 203 → PU gDF809 (rr 99850737 149262) 1000000 UDF809 (4000 + i) :=
  chkU_ok gDF809 (rr 99850737 149262) 1000000 UDF809 203 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_0 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (0 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_1 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (400 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_2 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (800 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_3 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (1200 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_4 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (1600 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_5 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (2000 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_6 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (2400 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_7 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (2800 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_8 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (3200 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_9 : ∀ i, i < 400 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (3600 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF809_10 : ∀ i, i < 203 → PL gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 (4000 + i) :=
  chkL_ok gDF809 (rr 99850737 149262) e0DF809 1000000 LDF809 203 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF809_0 : ∀ m, m < 2000 → TbOKF (4 * (-4417747 : ℤ) + 1) trDF809 stDF809 pdDF809 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF809_1 : ∀ i, i < 2000 → TbOKF (4 * (-4417747 : ℤ) + 1) trDF809 stDF809 pdDF809 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF809_2 : ∀ i, i < 204 → TbOKF (4 * (-4417747 : ℤ) + 1) trDF809 stDF809 pdDF809 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF809_0 : Q.Le XDF809_0 (LwE gDF809 UDF809 LDF809 ADF809 250) := by unfold XDF809_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_1 : Q.Le XDF809_1 (LwS gDF809 (UDF809.drop 251) (LDF809.drop 251) (ADF809.drop 251) 251 250 XDF809_0) := by
  unfold XDF809_1 XDF809_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_2 : Q.Le XDF809_2 (LwS gDF809 (UDF809.drop 501) (LDF809.drop 501) (ADF809.drop 501) 501 250 XDF809_1) := by
  unfold XDF809_2 XDF809_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_3 : Q.Le XDF809_3 (LwS gDF809 (UDF809.drop 751) (LDF809.drop 751) (ADF809.drop 751) 751 250 XDF809_2) := by
  unfold XDF809_3 XDF809_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF809_4 : Q.Le XDF809_4 (LwS gDF809 (UDF809.drop 1001) (LDF809.drop 1001) (ADF809.drop 1001) 1001 250 XDF809_3) := by
  unfold XDF809_4 XDF809_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
