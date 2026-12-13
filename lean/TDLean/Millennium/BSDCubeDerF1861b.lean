/-
  TDLean.Millennium.BSDCubeDerF1861b -- kernel checks `tUDF1861_0` … `lwFDF1861_24` of `BSDCubeDerF1861` (generated; see `BSDCubeDerF1861`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1861a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1861_0 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (0 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1861_1 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (400 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1861_2 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (800 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1861_3 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (1200 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1861_4 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (1600 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1861_5 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (2000 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_6 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (2400 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_7 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (2800 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_8 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (3200 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_9 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (3600 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_10 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (4000 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_11 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (4400 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_12 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (4800 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_13 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (5200 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_14 : ∀ i, i < 400 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (5600 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1861_15 : ∀ i, i < 141 → PU2 gDF1861 (rr 99887561 112438) 1000000 UDF1861 (6000 + i) :=
  chkU2_ok gDF1861 (rr 99887561 112438) 1000000 UDF1861 141 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_0 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (0 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1861_1 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (400 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1861_2 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (800 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1861_3 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (1200 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1861_4 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (1600 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1861_5 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (2000 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_6 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (2400 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_7 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (2800 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_8 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (3200 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_9 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (3600 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_10 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (4000 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_11 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (4400 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_12 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (4800 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_13 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (5200 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_14 : ∀ i, i < 400 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (5600 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1861_15 : ∀ i, i < 141 → PL2 gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 (6000 + i) :=
  chkL2_ok gDF1861 (rr 99887561 112438) e0DF1861 1000000 LDF1861 141 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99887561 112438) 2000)) && decide (Q.Le 0 (pwQ e0DF1861 2000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 4000)) && decide (Q.Le 0 (pwQ e0DF1861 4000)) && decide (Q.Le 0 (pwQ (rr 99887561 112438) 6000)) && decide (Q.Le 0 (pwQ e0DF1861 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1861_0 : ∀ m, m < 2000 → TbOKF (4 * (-23377417 : ℤ) + 1) trDF1861 stDF1861 pdDF1861 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1861_1 : ∀ i, i < 2000 → TbOKF (4 * (-23377417 : ℤ) + 1) trDF1861 stDF1861 pdDF1861 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1861_2 : ∀ i, i < 2000 → TbOKF (4 * (-23377417 : ℤ) + 1) trDF1861 stDF1861 pdDF1861 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1861_3 : ∀ i, i < 142 → TbOKF (4 * (-23377417 : ℤ) + 1) trDF1861 stDF1861 pdDF1861 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1861_0 : Q.Le XDF1861_0 (LwE gDF1861 UDF1861 LDF1861 ADF1861 250) := by unfold XDF1861_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_1 : Q.Le XDF1861_1 (LwS gDF1861 (UDF1861.drop 251) (LDF1861.drop 251) (ADF1861.drop 251) 251 250 XDF1861_0) := by
  unfold XDF1861_1 XDF1861_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_2 : Q.Le XDF1861_2 (LwS gDF1861 (UDF1861.drop 501) (LDF1861.drop 501) (ADF1861.drop 501) 501 250 XDF1861_1) := by
  unfold XDF1861_2 XDF1861_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_3 : Q.Le XDF1861_3 (LwS gDF1861 (UDF1861.drop 751) (LDF1861.drop 751) (ADF1861.drop 751) 751 250 XDF1861_2) := by
  unfold XDF1861_3 XDF1861_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_4 : Q.Le XDF1861_4 (LwS gDF1861 (UDF1861.drop 1001) (LDF1861.drop 1001) (ADF1861.drop 1001) 1001 250 XDF1861_3) := by
  unfold XDF1861_4 XDF1861_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_5 : Q.Le XDF1861_5 (LwS gDF1861 (UDF1861.drop 1251) (LDF1861.drop 1251) (ADF1861.drop 1251) 1251 250 XDF1861_4) := by
  unfold XDF1861_5 XDF1861_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_6 : Q.Le XDF1861_6 (LwS gDF1861 (UDF1861.drop 1501) (LDF1861.drop 1501) (ADF1861.drop 1501) 1501 250 XDF1861_5) := by
  unfold XDF1861_6 XDF1861_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_7 : Q.Le XDF1861_7 (LwS gDF1861 (UDF1861.drop 1751) (LDF1861.drop 1751) (ADF1861.drop 1751) 1751 250 XDF1861_6) := by
  unfold XDF1861_7 XDF1861_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_8 : Q.Le XDF1861_8 (LwS gDF1861 (UDF1861.drop 2001) (LDF1861.drop 2001) (ADF1861.drop 2001) 2001 250 XDF1861_7) := by
  unfold XDF1861_8 XDF1861_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_9 : Q.Le XDF1861_9 (LwS gDF1861 (UDF1861.drop 2251) (LDF1861.drop 2251) (ADF1861.drop 2251) 2251 250 XDF1861_8) := by
  unfold XDF1861_9 XDF1861_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_10 : Q.Le XDF1861_10 (LwS gDF1861 (UDF1861.drop 2501) (LDF1861.drop 2501) (ADF1861.drop 2501) 2501 250 XDF1861_9) := by
  unfold XDF1861_10 XDF1861_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_11 : Q.Le XDF1861_11 (LwS gDF1861 (UDF1861.drop 2751) (LDF1861.drop 2751) (ADF1861.drop 2751) 2751 250 XDF1861_10) := by
  unfold XDF1861_11 XDF1861_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_12 : Q.Le XDF1861_12 (LwS gDF1861 (UDF1861.drop 3001) (LDF1861.drop 3001) (ADF1861.drop 3001) 3001 250 XDF1861_11) := by
  unfold XDF1861_12 XDF1861_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_13 : Q.Le XDF1861_13 (LwS gDF1861 (UDF1861.drop 3251) (LDF1861.drop 3251) (ADF1861.drop 3251) 3251 250 XDF1861_12) := by
  unfold XDF1861_13 XDF1861_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_14 : Q.Le XDF1861_14 (LwS gDF1861 (UDF1861.drop 3501) (LDF1861.drop 3501) (ADF1861.drop 3501) 3501 250 XDF1861_13) := by
  unfold XDF1861_14 XDF1861_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_15 : Q.Le XDF1861_15 (LwS gDF1861 (UDF1861.drop 3751) (LDF1861.drop 3751) (ADF1861.drop 3751) 3751 250 XDF1861_14) := by
  unfold XDF1861_15 XDF1861_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_16 : Q.Le XDF1861_16 (LwS gDF1861 (UDF1861.drop 4001) (LDF1861.drop 4001) (ADF1861.drop 4001) 4001 250 XDF1861_15) := by
  unfold XDF1861_16 XDF1861_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_17 : Q.Le XDF1861_17 (LwS gDF1861 (UDF1861.drop 4251) (LDF1861.drop 4251) (ADF1861.drop 4251) 4251 250 XDF1861_16) := by
  unfold XDF1861_17 XDF1861_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_18 : Q.Le XDF1861_18 (LwS gDF1861 (UDF1861.drop 4501) (LDF1861.drop 4501) (ADF1861.drop 4501) 4501 250 XDF1861_17) := by
  unfold XDF1861_18 XDF1861_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_19 : Q.Le XDF1861_19 (LwS gDF1861 (UDF1861.drop 4751) (LDF1861.drop 4751) (ADF1861.drop 4751) 4751 250 XDF1861_18) := by
  unfold XDF1861_19 XDF1861_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_20 : Q.Le XDF1861_20 (LwS gDF1861 (UDF1861.drop 5001) (LDF1861.drop 5001) (ADF1861.drop 5001) 5001 250 XDF1861_19) := by
  unfold XDF1861_20 XDF1861_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_21 : Q.Le XDF1861_21 (LwS gDF1861 (UDF1861.drop 5251) (LDF1861.drop 5251) (ADF1861.drop 5251) 5251 250 XDF1861_20) := by
  unfold XDF1861_21 XDF1861_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_22 : Q.Le XDF1861_22 (LwS gDF1861 (UDF1861.drop 5501) (LDF1861.drop 5501) (ADF1861.drop 5501) 5501 250 XDF1861_21) := by
  unfold XDF1861_22 XDF1861_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_23 : Q.Le XDF1861_23 (LwS gDF1861 (UDF1861.drop 5751) (LDF1861.drop 5751) (ADF1861.drop 5751) 5751 250 XDF1861_22) := by
  unfold XDF1861_23 XDF1861_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1861_24 : Q.Le XDF1861_24 (LwS gDF1861 (UDF1861.drop 6001) (LDF1861.drop 6001) (ADF1861.drop 6001) 6001 141 XDF1861_23) := by
  unfold XDF1861_24 XDF1861_23; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
