/-
  TDLean.Millennium.BSDCubeDerF1151b -- kernel checks `tUDF1151_0` … `lwFDF1151_7` of `BSDCubeDerF1151` (generated; see `BSDCubeDerF1151`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1151a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1151_0 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (0 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1151_1 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (400 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1151_2 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (800 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1151_3 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (1200 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1151_4 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (1600 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1151_5 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (2000 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_6 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (2400 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_7 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (2800 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_8 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (3200 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_9 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (3600 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_10 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (4000 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_11 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (4400 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_12 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (4800 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_13 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (5200 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_14 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (5600 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_15 : ∀ i, i < 400 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (6000 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1151_16 : ∀ i, i < 178 → PU gDF1151 (rr 99895105 104894) 1000000 UDF1151 (6400 + i) :=
  chkU_ok gDF1151 (rr 99895105 104894) 1000000 UDF1151 178 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_0 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (0 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1151_1 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (400 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1151_2 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (800 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1151_3 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (1200 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1151_4 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (1600 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1151_5 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (2000 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_6 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (2400 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_7 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (2800 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_8 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (3200 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_9 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (3600 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_10 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (4000 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_11 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (4400 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_12 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (4800 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_13 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (5200 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_14 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (5600 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_15 : ∀ i, i < 400 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (6000 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 6000)) && decide (Q.Le 0 (pwQ e0DF1151 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1151_16 : ∀ i, i < 178 → PL gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 (6400 + i) :=
  chkL_ok gDF1151 (rr 99895105 104894) e0DF1151 1000000 LDF1151 178 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99895105 104894) 2000)) && decide (Q.Le 0 (pwQ e0DF1151 2000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 4000)) && decide (Q.Le 0 (pwQ e0DF1151 4000)) && decide (Q.Le 0 (pwQ (rr 99895105 104894) 6000)) && decide (Q.Le 0 (pwQ e0DF1151 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1151_0 : ∀ m, m < 2000 → TbOKF (4 * (-8942407 : ℤ) + 1) trDF1151 stDF1151 pdDF1151 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1151_1 : ∀ i, i < 2000 → TbOKF (4 * (-8942407 : ℤ) + 1) trDF1151 stDF1151 pdDF1151 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1151_2 : ∀ i, i < 2000 → TbOKF (4 * (-8942407 : ℤ) + 1) trDF1151 stDF1151 pdDF1151 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1151_3 : ∀ i, i < 579 → TbOKF (4 * (-8942407 : ℤ) + 1) trDF1151 stDF1151 pdDF1151 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1151_0 : Q.Le XDF1151_0 (LwE gDF1151 UDF1151 LDF1151 ADF1151 250) := by unfold XDF1151_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_1 : Q.Le XDF1151_1 (LwS gDF1151 (UDF1151.drop 251) (LDF1151.drop 251) (ADF1151.drop 251) 251 250 XDF1151_0) := by
  unfold XDF1151_1 XDF1151_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_2 : Q.Le XDF1151_2 (LwS gDF1151 (UDF1151.drop 501) (LDF1151.drop 501) (ADF1151.drop 501) 501 250 XDF1151_1) := by
  unfold XDF1151_2 XDF1151_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_3 : Q.Le XDF1151_3 (LwS gDF1151 (UDF1151.drop 751) (LDF1151.drop 751) (ADF1151.drop 751) 751 250 XDF1151_2) := by
  unfold XDF1151_3 XDF1151_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_4 : Q.Le XDF1151_4 (LwS gDF1151 (UDF1151.drop 1001) (LDF1151.drop 1001) (ADF1151.drop 1001) 1001 250 XDF1151_3) := by
  unfold XDF1151_4 XDF1151_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_5 : Q.Le XDF1151_5 (LwS gDF1151 (UDF1151.drop 1251) (LDF1151.drop 1251) (ADF1151.drop 1251) 1251 250 XDF1151_4) := by
  unfold XDF1151_5 XDF1151_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_6 : Q.Le XDF1151_6 (LwS gDF1151 (UDF1151.drop 1501) (LDF1151.drop 1501) (ADF1151.drop 1501) 1501 250 XDF1151_5) := by
  unfold XDF1151_6 XDF1151_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1151_7 : Q.Le XDF1151_7 (LwS gDF1151 (UDF1151.drop 1751) (LDF1151.drop 1751) (ADF1151.drop 1751) 1751 250 XDF1151_6) := by
  unfold XDF1151_7 XDF1151_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
