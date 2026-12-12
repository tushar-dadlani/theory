/-
  TDLean.Millennium.BSDCubeDerF1303b -- kernel checks `tUDF1303_0` … `lwFDF1303_4` of `BSDCubeDerF1303` (generated; see `BSDCubeDerF1303`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1303a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1303_0 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (0 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_1 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (400 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_2 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (800 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_3 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (1200 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_4 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (1600 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_5 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (2000 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_6 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (2400 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_7 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (2800 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_8 : ∀ i, i < 400 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (3200 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1303_9 : ∀ i, i < 308 → PU gDF1303 (rr 99839427 160572) 1000000 UDF1303 (3600 + i) :=
  chkU_ok gDF1303 (rr 99839427 160572) 1000000 UDF1303 308 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_0 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (0 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_1 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (400 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_2 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (800 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_3 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (1200 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_4 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (1600 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_5 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (2000 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_6 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (2400 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_7 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (2800 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_8 : ∀ i, i < 400 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (3200 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1303_9 : ∀ i, i < 308 → PL gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 (3600 + i) :=
  chkL_ok gDF1303 (rr 99839427 160572) e0DF1303 1000000 LDF1303 308 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1303_0 : ∀ m, m < 2000 → TbOKF (4 * (-11460211 : ℤ) + 1) trDF1303 stDF1303 pdDF1303 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1303_1 : ∀ i, i < 1909 → TbOKF (4 * (-11460211 : ℤ) + 1) trDF1303 stDF1303 pdDF1303 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1303_0 : Q.Le XDF1303_0 (LwE gDF1303 UDF1303 LDF1303 ADF1303 250) := by unfold XDF1303_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_1 : Q.Le XDF1303_1 (LwS gDF1303 (UDF1303.drop 251) (LDF1303.drop 251) (ADF1303.drop 251) 251 250 XDF1303_0) := by
  unfold XDF1303_1 XDF1303_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_2 : Q.Le XDF1303_2 (LwS gDF1303 (UDF1303.drop 501) (LDF1303.drop 501) (ADF1303.drop 501) 501 250 XDF1303_1) := by
  unfold XDF1303_2 XDF1303_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_3 : Q.Le XDF1303_3 (LwS gDF1303 (UDF1303.drop 751) (LDF1303.drop 751) (ADF1303.drop 751) 751 250 XDF1303_2) := by
  unfold XDF1303_3 XDF1303_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1303_4 : Q.Le XDF1303_4 (LwS gDF1303 (UDF1303.drop 1001) (LDF1303.drop 1001) (ADF1303.drop 1001) 1001 250 XDF1303_3) := by
  unfold XDF1303_4 XDF1303_3; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
