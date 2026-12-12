/-
  TDLean.Millennium.BSDCubeDerF1231b -- kernel checks `tUDF1231_0` … `lwFDF1231_3` of `BSDCubeDerF1231` (generated; see `BSDCubeDerF1231`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1231a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1231_0 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (0 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_1 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (400 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_2 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (800 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_3 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (1200 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_4 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (1600 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_5 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (2000 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_6 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (2400 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_7 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (2800 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_8 : ∀ i, i < 400 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (3200 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1231_9 : ∀ i, i < 92 → PU gDF1231 (rr 99830113 169886) 1000000 UDF1231 (3600 + i) :=
  chkU_ok gDF1231 (rr 99830113 169886) 1000000 UDF1231 92 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_0 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (0 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_1 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (400 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_2 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (800 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_3 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (1200 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_4 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (1600 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_5 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (2000 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_6 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (2400 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_7 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (2800 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_8 : ∀ i, i < 400 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (3200 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1231_9 : ∀ i, i < 92 → PL gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 (3600 + i) :=
  chkL_ok gDF1231 (rr 99830113 169886) e0DF1231 1000000 LDF1231 92 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1231_0 : ∀ m, m < 2000 → TbOKF (4 * (-10228687 : ℤ) + 1) trDF1231 stDF1231 pdDF1231 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1231_1 : ∀ i, i < 1693 → TbOKF (4 * (-10228687 : ℤ) + 1) trDF1231 stDF1231 pdDF1231 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1231_0 : Q.Le XDF1231_0 (LwE gDF1231 UDF1231 LDF1231 ADF1231 250) := by unfold XDF1231_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_1 : Q.Le XDF1231_1 (LwS gDF1231 (UDF1231.drop 251) (LDF1231.drop 251) (ADF1231.drop 251) 251 250 XDF1231_0) := by
  unfold XDF1231_1 XDF1231_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_2 : Q.Le XDF1231_2 (LwS gDF1231 (UDF1231.drop 501) (LDF1231.drop 501) (ADF1231.drop 501) 501 250 XDF1231_1) := by
  unfold XDF1231_2 XDF1231_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1231_3 : Q.Le XDF1231_3 (LwS gDF1231 (UDF1231.drop 751) (LDF1231.drop 751) (ADF1231.drop 751) 751 250 XDF1231_2) := by
  unfold XDF1231_3 XDF1231_2; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
