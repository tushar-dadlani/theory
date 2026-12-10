/-
  TDLean.Millennium.BSDCubeDerF1021b -- kernel checks `tUDF1021_0` … `lwFDF1021_6` of `BSDCubeDerF1021` (generated; see `BSDCubeDerF1021`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1021a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1021_0 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (0 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_1 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (400 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_2 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (800 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_3 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (1200 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_4 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (1600 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_5 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (2000 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_6 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (2400 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_7 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (2800 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_8 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (3200 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_9 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (3600 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_10 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (4000 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_11 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (4400 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_12 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (4800 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_13 : ∀ i, i < 400 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (5200 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1021_14 : ∀ i, i < 235 → PU gDF1021 (rr 99881682 118317) 1000000 UDF1021 (5600 + i) :=
  chkU_ok gDF1021 (rr 99881682 118317) 1000000 UDF1021 235 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_0 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (0 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_1 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (400 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_2 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (800 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_3 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (1200 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_4 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (1600 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_5 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (2000 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 2000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_6 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (2400 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 2400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_7 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (2800 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 2800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_8 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (3200 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 3200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_9 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (3600 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 3600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_10 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (4000 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 4000 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_11 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (4400 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 4400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_12 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (4800 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 4800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_13 : ∀ i, i < 400 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (5200 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 400 5200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1021_14 : ∀ i, i < 235 → PL gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 (5600 + i) :=
  chkL_ok gDF1021 (rr 99881682 118317) e0DF1021 1000000 LDF1021 235 5600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem htbDF1021_0 : ∀ m, m < 2000 → TbOKF (4 * (-7036477 : ℤ) + 1) trDF1021 stDF1021 pdDF1021 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1021_1 : ∀ i, i < 2000 → TbOKF (4 * (-7036477 : ℤ) + 1) trDF1021 stDF1021 pdDF1021 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1021_2 : ∀ i, i < 1836 → TbOKF (4 * (-7036477 : ℤ) + 1) trDF1021 stDF1021 pdDF1021 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1021_0 : Q.Le XDF1021_0 (LwE gDF1021 UDF1021 LDF1021 ADF1021 250) := by unfold XDF1021_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_1 : Q.Le XDF1021_1 (LwS gDF1021 (UDF1021.drop 251) (LDF1021.drop 251) (ADF1021.drop 251) 251 250 XDF1021_0) := by
  unfold XDF1021_1 XDF1021_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_2 : Q.Le XDF1021_2 (LwS gDF1021 (UDF1021.drop 501) (LDF1021.drop 501) (ADF1021.drop 501) 501 250 XDF1021_1) := by
  unfold XDF1021_2 XDF1021_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_3 : Q.Le XDF1021_3 (LwS gDF1021 (UDF1021.drop 751) (LDF1021.drop 751) (ADF1021.drop 751) 751 250 XDF1021_2) := by
  unfold XDF1021_3 XDF1021_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_4 : Q.Le XDF1021_4 (LwS gDF1021 (UDF1021.drop 1001) (LDF1021.drop 1001) (ADF1021.drop 1001) 1001 250 XDF1021_3) := by
  unfold XDF1021_4 XDF1021_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_5 : Q.Le XDF1021_5 (LwS gDF1021 (UDF1021.drop 1251) (LDF1021.drop 1251) (ADF1021.drop 1251) 1251 250 XDF1021_4) := by
  unfold XDF1021_5 XDF1021_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1021_6 : Q.Le XDF1021_6 (LwS gDF1021 (UDF1021.drop 1501) (LDF1021.drop 1501) (ADF1021.drop 1501) 1501 250 XDF1021_5) := by
  unfold XDF1021_6 XDF1021_5; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
