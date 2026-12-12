/-
  TDLean.Millennium.BSDCubeDerF1237b -- kernel checks `tUDF1237_0` … `lwFDF1237_8` of `BSDCubeDerF1237` (generated; see `BSDCubeDerF1237`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1237a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1237_0 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (0 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1237_1 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (400 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1237_2 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (800 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1237_3 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (1200 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1237_4 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (1600 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1237_5 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (2000 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_6 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (2400 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_7 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (2800 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_8 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (3200 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_9 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (3600 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_10 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (4000 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_11 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (4400 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_12 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (4800 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_13 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (5200 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_14 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (5600 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_15 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (6000 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_16 : ∀ i, i < 400 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (6400 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1237_17 : ∀ i, i < 270 → PU gDF1237 (rr 99902316 97683) 1000000 UDF1237 (6800 + i) :=
  chkU_ok gDF1237 (rr 99902316 97683) 1000000 UDF1237 270 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_0 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (0 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1237_1 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (400 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1237_2 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (800 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1237_3 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (1200 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1237_4 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (1600 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1237_5 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (2000 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_6 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (2400 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_7 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (2800 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_8 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (3200 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_9 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (3600 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_10 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (4000 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_11 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (4400 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_12 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (4800 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_13 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (5200 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_14 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (5600 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_15 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (6000 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000)) && decide (Q.Le 0 (pwQ e0DF1237 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_16 : ∀ i, i < 400 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (6400 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000)) && decide (Q.Le 0 (pwQ e0DF1237 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1237_17 : ∀ i, i < 270 → PL gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 (6800 + i) :=
  chkL_ok gDF1237 (rr 99902316 97683) e0DF1237 1000000 LDF1237 270 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99902316 97683) 2000)) && decide (Q.Le 0 (pwQ e0DF1237 2000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 4000)) && decide (Q.Le 0 (pwQ e0DF1237 4000)) && decide (Q.Le 0 (pwQ (rr 99902316 97683) 6000)) && decide (Q.Le 0 (pwQ e0DF1237 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1237_0 : ∀ m, m < 2000 → TbOKF (4 * (-10328641 : ℤ) + 1) trDF1237 stDF1237 pdDF1237 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1237_1 : ∀ i, i < 2000 → TbOKF (4 * (-10328641 : ℤ) + 1) trDF1237 stDF1237 pdDF1237 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1237_2 : ∀ i, i < 2000 → TbOKF (4 * (-10328641 : ℤ) + 1) trDF1237 stDF1237 pdDF1237 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1237_3 : ∀ i, i < 1071 → TbOKF (4 * (-10328641 : ℤ) + 1) trDF1237 stDF1237 pdDF1237 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1237_0 : Q.Le XDF1237_0 (LwE gDF1237 UDF1237 LDF1237 ADF1237 250) := by unfold XDF1237_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_1 : Q.Le XDF1237_1 (LwS gDF1237 (UDF1237.drop 251) (LDF1237.drop 251) (ADF1237.drop 251) 251 250 XDF1237_0) := by
  unfold XDF1237_1 XDF1237_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_2 : Q.Le XDF1237_2 (LwS gDF1237 (UDF1237.drop 501) (LDF1237.drop 501) (ADF1237.drop 501) 501 250 XDF1237_1) := by
  unfold XDF1237_2 XDF1237_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_3 : Q.Le XDF1237_3 (LwS gDF1237 (UDF1237.drop 751) (LDF1237.drop 751) (ADF1237.drop 751) 751 250 XDF1237_2) := by
  unfold XDF1237_3 XDF1237_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_4 : Q.Le XDF1237_4 (LwS gDF1237 (UDF1237.drop 1001) (LDF1237.drop 1001) (ADF1237.drop 1001) 1001 250 XDF1237_3) := by
  unfold XDF1237_4 XDF1237_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_5 : Q.Le XDF1237_5 (LwS gDF1237 (UDF1237.drop 1251) (LDF1237.drop 1251) (ADF1237.drop 1251) 1251 250 XDF1237_4) := by
  unfold XDF1237_5 XDF1237_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_6 : Q.Le XDF1237_6 (LwS gDF1237 (UDF1237.drop 1501) (LDF1237.drop 1501) (ADF1237.drop 1501) 1501 250 XDF1237_5) := by
  unfold XDF1237_6 XDF1237_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_7 : Q.Le XDF1237_7 (LwS gDF1237 (UDF1237.drop 1751) (LDF1237.drop 1751) (ADF1237.drop 1751) 1751 250 XDF1237_6) := by
  unfold XDF1237_7 XDF1237_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1237_8 : Q.Le XDF1237_8 (LwS gDF1237 (UDF1237.drop 2001) (LDF1237.drop 2001) (ADF1237.drop 2001) 2001 250 XDF1237_7) := by
  unfold XDF1237_8 XDF1237_7; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
