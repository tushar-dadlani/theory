/-
  TDLean.Millennium.BSDCubeDerF1259b -- kernel checks `tUDF1259_0` … `lwFDF1259_8` of `BSDCubeDerF1259` (generated; see `BSDCubeDerF1259`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1259a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1259_0 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (0 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1259_1 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (400 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1259_2 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (800 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1259_3 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (1200 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1259_4 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (1600 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1259_5 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (2000 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_6 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (2400 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_7 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (2800 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_8 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (3200 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_9 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (3600 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_10 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (4000 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_11 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (4400 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_12 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (4800 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_13 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (5200 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_14 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (5600 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_15 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (6000 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_16 : ∀ i, i < 400 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (6400 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1259_17 : ∀ i, i < 396 → PU gDF1259 (rr 99904092 95907) 1000000 UDF1259 (6800 + i) :=
  chkU_ok gDF1259 (rr 99904092 95907) 1000000 UDF1259 396 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_0 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (0 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1259_1 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (400 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1259_2 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (800 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1259_3 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (1200 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1259_4 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (1600 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1259_5 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (2000 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_6 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (2400 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_7 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (2800 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_8 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (3200 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_9 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (3600 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_10 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (4000 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_11 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (4400 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_12 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (4800 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_13 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (5200 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_14 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (5600 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_15 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (6000 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000)) && decide (Q.Le 0 (pwQ e0DF1259 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_16 : ∀ i, i < 400 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (6400 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000)) && decide (Q.Le 0 (pwQ e0DF1259 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1259_17 : ∀ i, i < 396 → PL gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 (6800 + i) :=
  chkL_ok gDF1259 (rr 99904092 95907) e0DF1259 1000000 LDF1259 396 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99904092 95907) 2000)) && decide (Q.Le 0 (pwQ e0DF1259 2000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 4000)) && decide (Q.Le 0 (pwQ e0DF1259 4000)) && decide (Q.Le 0 (pwQ (rr 99904092 95907) 6000)) && decide (Q.Le 0 (pwQ e0DF1259 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1259_0 : ∀ m, m < 2000 → TbOKF (4 * (-10699297 : ℤ) + 1) trDF1259 stDF1259 pdDF1259 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1259_1 : ∀ i, i < 2000 → TbOKF (4 * (-10699297 : ℤ) + 1) trDF1259 stDF1259 pdDF1259 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1259_2 : ∀ i, i < 2000 → TbOKF (4 * (-10699297 : ℤ) + 1) trDF1259 stDF1259 pdDF1259 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1259_3 : ∀ i, i < 1197 → TbOKF (4 * (-10699297 : ℤ) + 1) trDF1259 stDF1259 pdDF1259 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1259_0 : Q.Le XDF1259_0 (LwE gDF1259 UDF1259 LDF1259 ADF1259 250) := by unfold XDF1259_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_1 : Q.Le XDF1259_1 (LwS gDF1259 (UDF1259.drop 251) (LDF1259.drop 251) (ADF1259.drop 251) 251 250 XDF1259_0) := by
  unfold XDF1259_1 XDF1259_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_2 : Q.Le XDF1259_2 (LwS gDF1259 (UDF1259.drop 501) (LDF1259.drop 501) (ADF1259.drop 501) 501 250 XDF1259_1) := by
  unfold XDF1259_2 XDF1259_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_3 : Q.Le XDF1259_3 (LwS gDF1259 (UDF1259.drop 751) (LDF1259.drop 751) (ADF1259.drop 751) 751 250 XDF1259_2) := by
  unfold XDF1259_3 XDF1259_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_4 : Q.Le XDF1259_4 (LwS gDF1259 (UDF1259.drop 1001) (LDF1259.drop 1001) (ADF1259.drop 1001) 1001 250 XDF1259_3) := by
  unfold XDF1259_4 XDF1259_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_5 : Q.Le XDF1259_5 (LwS gDF1259 (UDF1259.drop 1251) (LDF1259.drop 1251) (ADF1259.drop 1251) 1251 250 XDF1259_4) := by
  unfold XDF1259_5 XDF1259_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_6 : Q.Le XDF1259_6 (LwS gDF1259 (UDF1259.drop 1501) (LDF1259.drop 1501) (ADF1259.drop 1501) 1501 250 XDF1259_5) := by
  unfold XDF1259_6 XDF1259_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_7 : Q.Le XDF1259_7 (LwS gDF1259 (UDF1259.drop 1751) (LDF1259.drop 1751) (ADF1259.drop 1751) 1751 250 XDF1259_6) := by
  unfold XDF1259_7 XDF1259_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1259_8 : Q.Le XDF1259_8 (LwS gDF1259 (UDF1259.drop 2001) (LDF1259.drop 2001) (ADF1259.drop 2001) 2001 250 XDF1259_7) := by
  unfold XDF1259_8 XDF1259_7; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
