/-
  TDLean.Millennium.BSDCubeDerF1933b -- kernel checks `tUDF1933_0` … `lwFDF1933_25` of `BSDCubeDerF1933` (generated; see `BSDCubeDerF1933`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1933a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1933_0 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (0 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1933_1 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (400 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1933_2 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (800 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1933_3 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (1200 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1933_4 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (1600 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1933_5 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (2000 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_6 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (2400 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_7 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (2800 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_8 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (3200 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_9 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (3600 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_10 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (4000 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_11 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (4400 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_12 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (4800 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_13 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (5200 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_14 : ∀ i, i < 400 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (5600 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1933_15 : ∀ i, i < 378 → PU2 gDF1933 (rr 99891777 108222) 1000000 UDF1933 (6000 + i) :=
  chkU2_ok gDF1933 (rr 99891777 108222) 1000000 UDF1933 378 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_0 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (0 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1933_1 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (400 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1933_2 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (800 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1933_3 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (1200 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1933_4 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (1600 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1933_5 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (2000 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_6 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (2400 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_7 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (2800 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_8 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (3200 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_9 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (3600 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_10 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (4000 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_11 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (4400 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_12 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (4800 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_13 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (5200 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_14 : ∀ i, i < 400 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (5600 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1933_15 : ∀ i, i < 378 → PL2 gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 (6000 + i) :=
  chkL2_ok gDF1933 (rr 99891777 108222) e0DF1933 1000000 LDF1933 378 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99891777 108222) 2000)) && decide (Q.Le 0 (pwQ e0DF1933 2000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 4000)) && decide (Q.Le 0 (pwQ e0DF1933 4000)) && decide (Q.Le 0 (pwQ (rr 99891777 108222) 6000)) && decide (Q.Le 0 (pwQ e0DF1933 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1933_0 : ∀ m, m < 2000 → TbOKF (4 * (-25221301 : ℤ) + 1) trDF1933 stDF1933 pdDF1933 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1933_1 : ∀ i, i < 2000 → TbOKF (4 * (-25221301 : ℤ) + 1) trDF1933 stDF1933 pdDF1933 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1933_2 : ∀ i, i < 2000 → TbOKF (4 * (-25221301 : ℤ) + 1) trDF1933 stDF1933 pdDF1933 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1933_3 : ∀ i, i < 379 → TbOKF (4 * (-25221301 : ℤ) + 1) trDF1933 stDF1933 pdDF1933 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1933_0 : Q.Le XDF1933_0 (LwE gDF1933 UDF1933 LDF1933 ADF1933 250) := by unfold XDF1933_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_1 : Q.Le XDF1933_1 (LwS gDF1933 (UDF1933.drop 251) (LDF1933.drop 251) (ADF1933.drop 251) 251 250 XDF1933_0) := by
  unfold XDF1933_1 XDF1933_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_2 : Q.Le XDF1933_2 (LwS gDF1933 (UDF1933.drop 501) (LDF1933.drop 501) (ADF1933.drop 501) 501 250 XDF1933_1) := by
  unfold XDF1933_2 XDF1933_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_3 : Q.Le XDF1933_3 (LwS gDF1933 (UDF1933.drop 751) (LDF1933.drop 751) (ADF1933.drop 751) 751 250 XDF1933_2) := by
  unfold XDF1933_3 XDF1933_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_4 : Q.Le XDF1933_4 (LwS gDF1933 (UDF1933.drop 1001) (LDF1933.drop 1001) (ADF1933.drop 1001) 1001 250 XDF1933_3) := by
  unfold XDF1933_4 XDF1933_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_5 : Q.Le XDF1933_5 (LwS gDF1933 (UDF1933.drop 1251) (LDF1933.drop 1251) (ADF1933.drop 1251) 1251 250 XDF1933_4) := by
  unfold XDF1933_5 XDF1933_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_6 : Q.Le XDF1933_6 (LwS gDF1933 (UDF1933.drop 1501) (LDF1933.drop 1501) (ADF1933.drop 1501) 1501 250 XDF1933_5) := by
  unfold XDF1933_6 XDF1933_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_7 : Q.Le XDF1933_7 (LwS gDF1933 (UDF1933.drop 1751) (LDF1933.drop 1751) (ADF1933.drop 1751) 1751 250 XDF1933_6) := by
  unfold XDF1933_7 XDF1933_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_8 : Q.Le XDF1933_8 (LwS gDF1933 (UDF1933.drop 2001) (LDF1933.drop 2001) (ADF1933.drop 2001) 2001 250 XDF1933_7) := by
  unfold XDF1933_8 XDF1933_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_9 : Q.Le XDF1933_9 (LwS gDF1933 (UDF1933.drop 2251) (LDF1933.drop 2251) (ADF1933.drop 2251) 2251 250 XDF1933_8) := by
  unfold XDF1933_9 XDF1933_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_10 : Q.Le XDF1933_10 (LwS gDF1933 (UDF1933.drop 2501) (LDF1933.drop 2501) (ADF1933.drop 2501) 2501 250 XDF1933_9) := by
  unfold XDF1933_10 XDF1933_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_11 : Q.Le XDF1933_11 (LwS gDF1933 (UDF1933.drop 2751) (LDF1933.drop 2751) (ADF1933.drop 2751) 2751 250 XDF1933_10) := by
  unfold XDF1933_11 XDF1933_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_12 : Q.Le XDF1933_12 (LwS gDF1933 (UDF1933.drop 3001) (LDF1933.drop 3001) (ADF1933.drop 3001) 3001 250 XDF1933_11) := by
  unfold XDF1933_12 XDF1933_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_13 : Q.Le XDF1933_13 (LwS gDF1933 (UDF1933.drop 3251) (LDF1933.drop 3251) (ADF1933.drop 3251) 3251 250 XDF1933_12) := by
  unfold XDF1933_13 XDF1933_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_14 : Q.Le XDF1933_14 (LwS gDF1933 (UDF1933.drop 3501) (LDF1933.drop 3501) (ADF1933.drop 3501) 3501 250 XDF1933_13) := by
  unfold XDF1933_14 XDF1933_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_15 : Q.Le XDF1933_15 (LwS gDF1933 (UDF1933.drop 3751) (LDF1933.drop 3751) (ADF1933.drop 3751) 3751 250 XDF1933_14) := by
  unfold XDF1933_15 XDF1933_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_16 : Q.Le XDF1933_16 (LwS gDF1933 (UDF1933.drop 4001) (LDF1933.drop 4001) (ADF1933.drop 4001) 4001 250 XDF1933_15) := by
  unfold XDF1933_16 XDF1933_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_17 : Q.Le XDF1933_17 (LwS gDF1933 (UDF1933.drop 4251) (LDF1933.drop 4251) (ADF1933.drop 4251) 4251 250 XDF1933_16) := by
  unfold XDF1933_17 XDF1933_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_18 : Q.Le XDF1933_18 (LwS gDF1933 (UDF1933.drop 4501) (LDF1933.drop 4501) (ADF1933.drop 4501) 4501 250 XDF1933_17) := by
  unfold XDF1933_18 XDF1933_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_19 : Q.Le XDF1933_19 (LwS gDF1933 (UDF1933.drop 4751) (LDF1933.drop 4751) (ADF1933.drop 4751) 4751 250 XDF1933_18) := by
  unfold XDF1933_19 XDF1933_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_20 : Q.Le XDF1933_20 (LwS gDF1933 (UDF1933.drop 5001) (LDF1933.drop 5001) (ADF1933.drop 5001) 5001 250 XDF1933_19) := by
  unfold XDF1933_20 XDF1933_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_21 : Q.Le XDF1933_21 (LwS gDF1933 (UDF1933.drop 5251) (LDF1933.drop 5251) (ADF1933.drop 5251) 5251 250 XDF1933_20) := by
  unfold XDF1933_21 XDF1933_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_22 : Q.Le XDF1933_22 (LwS gDF1933 (UDF1933.drop 5501) (LDF1933.drop 5501) (ADF1933.drop 5501) 5501 250 XDF1933_21) := by
  unfold XDF1933_22 XDF1933_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_23 : Q.Le XDF1933_23 (LwS gDF1933 (UDF1933.drop 5751) (LDF1933.drop 5751) (ADF1933.drop 5751) 5751 250 XDF1933_22) := by
  unfold XDF1933_23 XDF1933_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_24 : Q.Le XDF1933_24 (LwS gDF1933 (UDF1933.drop 6001) (LDF1933.drop 6001) (ADF1933.drop 6001) 6001 250 XDF1933_23) := by
  unfold XDF1933_24 XDF1933_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1933_25 : Q.Le XDF1933_25 (LwS gDF1933 (UDF1933.drop 6251) (LDF1933.drop 6251) (ADF1933.drop 6251) 6251 128 XDF1933_24) := by
  unfold XDF1933_25 XDF1933_24; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
