/-
  TDLean.Millennium.BSDCubeDerF1277b -- kernel checks `tUDF1277_0` … `lwFDF1277_7` of `BSDCubeDerF1277` (generated; see `BSDCubeDerF1277`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1277a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1277_0 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (0 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1277_1 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (400 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1277_2 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (800 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1277_3 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (1200 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1277_4 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (1600 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1277_5 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (2000 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_6 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (2400 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_7 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (2800 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_8 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (3200 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_9 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (3600 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_10 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (4000 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_11 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (4400 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_12 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (4800 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_13 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (5200 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_14 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (5600 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_15 : ∀ i, i < 400 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (6000 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1277_16 : ∀ i, i < 235 → PU gDF1277 (rr 99905423 94576) 1000000 UDF1277 (6400 + i) :=
  chkU_ok gDF1277 (rr 99905423 94576) 1000000 UDF1277 235 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_0 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (0 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1277_1 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (400 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1277_2 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (800 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1277_3 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (1200 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1277_4 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (1600 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1277_5 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (2000 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_6 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (2400 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_7 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (2800 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_8 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (3200 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_9 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (3600 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_10 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (4000 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_11 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (4400 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_12 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (4800 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_13 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (5200 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_14 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (5600 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_15 : ∀ i, i < 400 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (6000 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 6000)) && decide (Q.Le 0 (pwQ e0DF1277 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1277_16 : ∀ i, i < 235 → PL gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 (6400 + i) :=
  chkL_ok gDF1277 (rr 99905423 94576) e0DF1277 1000000 LDF1277 235 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99905423 94576) 2000)) && decide (Q.Le 0 (pwQ e0DF1277 2000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 4000)) && decide (Q.Le 0 (pwQ e0DF1277 4000)) && decide (Q.Le 0 (pwQ (rr 99905423 94576) 6000)) && decide (Q.Le 0 (pwQ e0DF1277 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1277_0 : ∀ m, m < 2000 → TbOKF (4 * (-11007421 : ℤ) + 1) trDF1277 stDF1277 pdDF1277 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1277_1 : ∀ i, i < 2000 → TbOKF (4 * (-11007421 : ℤ) + 1) trDF1277 stDF1277 pdDF1277 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1277_2 : ∀ i, i < 2000 → TbOKF (4 * (-11007421 : ℤ) + 1) trDF1277 stDF1277 pdDF1277 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1277_3 : ∀ i, i < 636 → TbOKF (4 * (-11007421 : ℤ) + 1) trDF1277 stDF1277 pdDF1277 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1277_0 : Q.Le XDF1277_0 (LwE gDF1277 UDF1277 LDF1277 ADF1277 250) := by unfold XDF1277_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_1 : Q.Le XDF1277_1 (LwS gDF1277 (UDF1277.drop 251) (LDF1277.drop 251) (ADF1277.drop 251) 251 250 XDF1277_0) := by
  unfold XDF1277_1 XDF1277_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_2 : Q.Le XDF1277_2 (LwS gDF1277 (UDF1277.drop 501) (LDF1277.drop 501) (ADF1277.drop 501) 501 250 XDF1277_1) := by
  unfold XDF1277_2 XDF1277_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_3 : Q.Le XDF1277_3 (LwS gDF1277 (UDF1277.drop 751) (LDF1277.drop 751) (ADF1277.drop 751) 751 250 XDF1277_2) := by
  unfold XDF1277_3 XDF1277_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_4 : Q.Le XDF1277_4 (LwS gDF1277 (UDF1277.drop 1001) (LDF1277.drop 1001) (ADF1277.drop 1001) 1001 250 XDF1277_3) := by
  unfold XDF1277_4 XDF1277_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_5 : Q.Le XDF1277_5 (LwS gDF1277 (UDF1277.drop 1251) (LDF1277.drop 1251) (ADF1277.drop 1251) 1251 250 XDF1277_4) := by
  unfold XDF1277_5 XDF1277_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_6 : Q.Le XDF1277_6 (LwS gDF1277 (UDF1277.drop 1501) (LDF1277.drop 1501) (ADF1277.drop 1501) 1501 250 XDF1277_5) := by
  unfold XDF1277_6 XDF1277_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1277_7 : Q.Le XDF1277_7 (LwS gDF1277 (UDF1277.drop 1751) (LDF1277.drop 1751) (ADF1277.drop 1751) 1751 250 XDF1277_6) := by
  unfold XDF1277_7 XDF1277_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
