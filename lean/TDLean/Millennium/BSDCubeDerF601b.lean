/-
  TDLean.Millennium.BSDCubeDerF601b -- kernel checks `tUDF601_0` … `lwFDF601_7` of `BSDCubeDerF601` (generated; see `BSDCubeDerF601`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF601a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF601_0 : ∀ i, i < 400 → PU gDF601 (rr 99652212 347787) 1000000 UDF601 (0 + i) :=
  chkU_ok gDF601 (rr 99652212 347787) 1000000 UDF601 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF601_1 : ∀ i, i < 400 → PU gDF601 (rr 99652212 347787) 1000000 UDF601 (400 + i) :=
  chkU_ok gDF601 (rr 99652212 347787) 1000000 UDF601 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF601_2 : ∀ i, i < 400 → PU gDF601 (rr 99652212 347787) 1000000 UDF601 (800 + i) :=
  chkU_ok gDF601 (rr 99652212 347787) 1000000 UDF601 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF601_3 : ∀ i, i < 400 → PU gDF601 (rr 99652212 347787) 1000000 UDF601 (1200 + i) :=
  chkU_ok gDF601 (rr 99652212 347787) 1000000 UDF601 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF601_4 : ∀ i, i < 383 → PU gDF601 (rr 99652212 347787) 1000000 UDF601 (1600 + i) :=
  chkU_ok gDF601 (rr 99652212 347787) 1000000 UDF601 383 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF601_0 : ∀ i, i < 400 → PL gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 (0 + i) :=
  chkL_ok gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF601_1 : ∀ i, i < 400 → PL gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 (400 + i) :=
  chkL_ok gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF601_2 : ∀ i, i < 400 → PL gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 (800 + i) :=
  chkL_ok gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF601_3 : ∀ i, i < 400 → PL gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 (1200 + i) :=
  chkL_ok gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF601_4 : ∀ i, i < 383 → PL gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 (1600 + i) :=
  chkL_ok gDF601 (rr 99652212 347787) e0DF601 1000000 LDF601 383 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF601_0 : ∀ m, m < 1984 → TbOKF (4 * (-2438107 : ℤ) + 1) trDF601 stDF601 pdDF601 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF601_0 : Q.Le XDF601_0 (LwE gDF601 UDF601 LDF601 ADF601 250) := by unfold XDF601_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_1 : Q.Le XDF601_1 (LwS gDF601 (UDF601.drop 251) (LDF601.drop 251) (ADF601.drop 251) 251 250 XDF601_0) := by
  unfold XDF601_1 XDF601_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_2 : Q.Le XDF601_2 (LwS gDF601 (UDF601.drop 501) (LDF601.drop 501) (ADF601.drop 501) 501 250 XDF601_1) := by
  unfold XDF601_2 XDF601_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_3 : Q.Le XDF601_3 (LwS gDF601 (UDF601.drop 751) (LDF601.drop 751) (ADF601.drop 751) 751 250 XDF601_2) := by
  unfold XDF601_3 XDF601_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_4 : Q.Le XDF601_4 (LwS gDF601 (UDF601.drop 1001) (LDF601.drop 1001) (ADF601.drop 1001) 1001 250 XDF601_3) := by
  unfold XDF601_4 XDF601_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_5 : Q.Le XDF601_5 (LwS gDF601 (UDF601.drop 1251) (LDF601.drop 1251) (ADF601.drop 1251) 1251 250 XDF601_4) := by
  unfold XDF601_5 XDF601_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_6 : Q.Le XDF601_6 (LwS gDF601 (UDF601.drop 1501) (LDF601.drop 1501) (ADF601.drop 1501) 1501 250 XDF601_5) := by
  unfold XDF601_6 XDF601_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF601_7 : Q.Le XDF601_7 (LwS gDF601 (UDF601.drop 1751) (LDF601.drop 1751) (ADF601.drop 1751) 1751 233 XDF601_6) := by
  unfold XDF601_7 XDF601_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
