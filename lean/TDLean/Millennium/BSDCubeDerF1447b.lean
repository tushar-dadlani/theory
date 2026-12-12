/-
  TDLean.Millennium.BSDCubeDerF1447b -- kernel checks `tUDF1447_0` … `lwFDF1447_5` of `BSDCubeDerF1447` (generated; see `BSDCubeDerF1447`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1447a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1447_0 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (0 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_1 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (400 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_2 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (800 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_3 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (1200 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_4 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (1600 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_5 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (2000 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_6 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (2400 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_7 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (2800 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_8 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (3200 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_9 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (3600 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_10 : ∀ i, i < 400 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (4000 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1447_11 : ∀ i, i < 375 → PU gDF1447 (rr 99855395 144604) 1000000 UDF1447 (4400 + i) :=
  chkU_ok gDF1447 (rr 99855395 144604) 1000000 UDF1447 375 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_0 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (0 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_1 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (400 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_2 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (800 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_3 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (1200 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_4 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (1600 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_5 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (2000 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_6 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (2400 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_7 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (2800 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_8 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (3200 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_9 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (3600 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_10 : ∀ i, i < 400 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (4000 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1447_11 : ∀ i, i < 375 → PL gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 (4400 + i) :=
  chkL_ok gDF1447 (rr 99855395 144604) e0DF1447 1000000 LDF1447 375 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1447_0 : ∀ m, m < 2000 → TbOKF (4 * (-14133211 : ℤ) + 1) trDF1447 stDF1447 pdDF1447 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1447_1 : ∀ i, i < 2000 → TbOKF (4 * (-14133211 : ℤ) + 1) trDF1447 stDF1447 pdDF1447 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1447_2 : ∀ i, i < 776 → TbOKF (4 * (-14133211 : ℤ) + 1) trDF1447 stDF1447 pdDF1447 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1447_0 : Q.Le XDF1447_0 (LwE gDF1447 UDF1447 LDF1447 ADF1447 250) := by unfold XDF1447_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_1 : Q.Le XDF1447_1 (LwS gDF1447 (UDF1447.drop 251) (LDF1447.drop 251) (ADF1447.drop 251) 251 250 XDF1447_0) := by
  unfold XDF1447_1 XDF1447_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_2 : Q.Le XDF1447_2 (LwS gDF1447 (UDF1447.drop 501) (LDF1447.drop 501) (ADF1447.drop 501) 501 250 XDF1447_1) := by
  unfold XDF1447_2 XDF1447_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_3 : Q.Le XDF1447_3 (LwS gDF1447 (UDF1447.drop 751) (LDF1447.drop 751) (ADF1447.drop 751) 751 250 XDF1447_2) := by
  unfold XDF1447_3 XDF1447_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_4 : Q.Le XDF1447_4 (LwS gDF1447 (UDF1447.drop 1001) (LDF1447.drop 1001) (ADF1447.drop 1001) 1001 250 XDF1447_3) := by
  unfold XDF1447_4 XDF1447_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1447_5 : Q.Le XDF1447_5 (LwS gDF1447 (UDF1447.drop 1251) (LDF1447.drop 1251) (ADF1447.drop 1251) 1251 250 XDF1447_4) := by
  unfold XDF1447_5 XDF1447_4; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
