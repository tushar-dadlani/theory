/-
  TDLean.Millennium.BSDCubeDerF683b -- kernel checks `tUDF683_0` … `lwFDF683_5` of `BSDCubeDerF683` (generated; see `BSDCubeDerF683`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF683a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF683_0 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (0 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_1 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (400 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_2 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (800 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_3 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (1200 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_4 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (1600 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_5 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (2000 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_6 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (2400 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_7 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (2800 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_8 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (3200 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_9 : ∀ i, i < 400 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (3600 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF683_10 : ∀ i, i < 258 → PU gDF683 (rr 99823239 176760) 1000000 UDF683 (4000 + i) :=
  chkU_ok gDF683 (rr 99823239 176760) 1000000 UDF683 258 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_0 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (0 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_1 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (400 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_2 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (800 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_3 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (1200 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_4 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (1600 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_5 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (2000 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_6 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (2400 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_7 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (2800 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_8 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (3200 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_9 : ∀ i, i < 400 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (3600 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF683_10 : ∀ i, i < 258 → PL gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 (4000 + i) :=
  chkL_ok gDF683 (rr 99823239 176760) e0DF683 1000000 LDF683 258 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF683_0 : ∀ m, m < 2000 → TbOKF (4 * (-3148801 : ℤ) + 1) trDF683 stDF683 pdDF683 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF683_1 : ∀ i, i < 2000 → TbOKF (4 * (-3148801 : ℤ) + 1) trDF683 stDF683 pdDF683 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF683_2 : ∀ i, i < 259 → TbOKF (4 * (-3148801 : ℤ) + 1) trDF683 stDF683 pdDF683 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF683_0 : Q.Le XDF683_0 (LwE gDF683 UDF683 LDF683 ADF683 250) := by unfold XDF683_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_1 : Q.Le XDF683_1 (LwS gDF683 (UDF683.drop 251) (LDF683.drop 251) (ADF683.drop 251) 251 250 XDF683_0) := by
  unfold XDF683_1 XDF683_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_2 : Q.Le XDF683_2 (LwS gDF683 (UDF683.drop 501) (LDF683.drop 501) (ADF683.drop 501) 501 250 XDF683_1) := by
  unfold XDF683_2 XDF683_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_3 : Q.Le XDF683_3 (LwS gDF683 (UDF683.drop 751) (LDF683.drop 751) (ADF683.drop 751) 751 250 XDF683_2) := by
  unfold XDF683_3 XDF683_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_4 : Q.Le XDF683_4 (LwS gDF683 (UDF683.drop 1001) (LDF683.drop 1001) (ADF683.drop 1001) 1001 250 XDF683_3) := by
  unfold XDF683_4 XDF683_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF683_5 : Q.Le XDF683_5 (LwS gDF683 (UDF683.drop 1251) (LDF683.drop 1251) (ADF683.drop 1251) 1251 250 XDF683_4) := by
  unfold XDF683_5 XDF683_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
