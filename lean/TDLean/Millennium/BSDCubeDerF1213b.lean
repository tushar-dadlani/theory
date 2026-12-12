/-
  TDLean.Millennium.BSDCubeDerF1213b -- kernel checks `tUDF1213_0` … `lwFDF1213_3` of `BSDCubeDerF1213` (generated; see `BSDCubeDerF1213`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1213a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1213_0 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (0 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_1 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (400 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_2 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (800 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_3 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (1200 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_4 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (1600 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_5 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (2000 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_6 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (2400 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_7 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (2800 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_8 : ∀ i, i < 400 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (3200 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1213_9 : ∀ i, i < 38 → PU gDF1213 (rr 99827563 172436) 1000000 UDF1213 (3600 + i) :=
  chkU_ok gDF1213 (rr 99827563 172436) 1000000 UDF1213 38 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_0 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (0 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_1 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (400 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_2 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (800 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_3 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (1200 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_4 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (1600 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_5 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (2000 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_6 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (2400 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_7 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (2800 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_8 : ∀ i, i < 400 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (3200 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1213_9 : ∀ i, i < 38 → PL gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 (3600 + i) :=
  chkL_ok gDF1213 (rr 99827563 172436) e0DF1213 1000000 LDF1213 38 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1213_0 : ∀ m, m < 2000 → TbOKF (4 * (-9931741 : ℤ) + 1) trDF1213 stDF1213 pdDF1213 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1213_1 : ∀ i, i < 1639 → TbOKF (4 * (-9931741 : ℤ) + 1) trDF1213 stDF1213 pdDF1213 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1213_0 : Q.Le XDF1213_0 (LwE gDF1213 UDF1213 LDF1213 ADF1213 250) := by unfold XDF1213_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_1 : Q.Le XDF1213_1 (LwS gDF1213 (UDF1213.drop 251) (LDF1213.drop 251) (ADF1213.drop 251) 251 250 XDF1213_0) := by
  unfold XDF1213_1 XDF1213_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_2 : Q.Le XDF1213_2 (LwS gDF1213 (UDF1213.drop 501) (LDF1213.drop 501) (ADF1213.drop 501) 501 250 XDF1213_1) := by
  unfold XDF1213_2 XDF1213_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1213_3 : Q.Le XDF1213_3 (LwS gDF1213 (UDF1213.drop 751) (LDF1213.drop 751) (ADF1213.drop 751) 751 250 XDF1213_2) := by
  unfold XDF1213_3 XDF1213_2; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
