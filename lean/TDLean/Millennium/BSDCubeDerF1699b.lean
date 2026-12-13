/-
  TDLean.Millennium.BSDCubeDerF1699b -- kernel checks `tUDF1699_0` … `lwFDF1699_24` of `BSDCubeDerF1699` (generated; see `BSDCubeDerF1699`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1699a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1699_0 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (0 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1699_1 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (400 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1699_2 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (800 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1699_3 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (1200 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1699_4 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (1600 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1699_5 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (2000 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_6 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (2400 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_7 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (2800 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_8 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (3200 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_9 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (3600 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_10 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (4000 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_11 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (4400 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_12 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (4800 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_13 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (5200 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_14 : ∀ i, i < 400 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (5600 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1699_15 : ∀ i, i < 116 → PU3 gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 (6000 + i) :=
  chkU3_ok gDF1699 (rr 99876819 123180) 1000000 8 UDF1699 116 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_0 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (0 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1699_1 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (400 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1699_2 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (800 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1699_3 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (1200 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1699_4 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (1600 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1699_5 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (2000 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_6 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (2400 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_7 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (2800 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_8 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (3200 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_9 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (3600 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_10 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (4000 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_11 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (4400 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_12 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (4800 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_13 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (5200 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_14 : ∀ i, i < 400 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (5600 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1699_15 : ∀ i, i < 116 → PL3 gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 (6000 + i) :=
  chkL3_ok gDF1699 (rr 99876819 123180) e0DF1699 1000000 8 LDF1699 116 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99876819 123180) 2000)) && decide (Q.Le 0 (pwQ e0DF1699 2000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 4000)) && decide (Q.Le 0 (pwQ e0DF1699 4000)) && decide (Q.Le 0 (pwQ (rr 99876819 123180) 6000)) && decide (Q.Le 0 (pwQ e0DF1699 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1699_0 : ∀ m, m < 2000 → TbOKF (4 * (-19484557 : ℤ) + 1) trDF1699 stDF1699 pdDF1699 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1699_1 : ∀ i, i < 2000 → TbOKF (4 * (-19484557 : ℤ) + 1) trDF1699 stDF1699 pdDF1699 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1699_2 : ∀ i, i < 2000 → TbOKF (4 * (-19484557 : ℤ) + 1) trDF1699 stDF1699 pdDF1699 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1699_3 : ∀ i, i < 117 → TbOKF (4 * (-19484557 : ℤ) + 1) trDF1699 stDF1699 pdDF1699 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1699_0 : Q.Le XDF1699_0 (LwE gDF1699 UDF1699 LDF1699 ADF1699 250) := by unfold XDF1699_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_1 : Q.Le XDF1699_1 (LwS gDF1699 (UDF1699.drop 251) (LDF1699.drop 251) (ADF1699.drop 251) 251 250 XDF1699_0) := by
  unfold XDF1699_1 XDF1699_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_2 : Q.Le XDF1699_2 (LwS gDF1699 (UDF1699.drop 501) (LDF1699.drop 501) (ADF1699.drop 501) 501 250 XDF1699_1) := by
  unfold XDF1699_2 XDF1699_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_3 : Q.Le XDF1699_3 (LwS gDF1699 (UDF1699.drop 751) (LDF1699.drop 751) (ADF1699.drop 751) 751 250 XDF1699_2) := by
  unfold XDF1699_3 XDF1699_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_4 : Q.Le XDF1699_4 (LwS gDF1699 (UDF1699.drop 1001) (LDF1699.drop 1001) (ADF1699.drop 1001) 1001 250 XDF1699_3) := by
  unfold XDF1699_4 XDF1699_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_5 : Q.Le XDF1699_5 (LwS gDF1699 (UDF1699.drop 1251) (LDF1699.drop 1251) (ADF1699.drop 1251) 1251 250 XDF1699_4) := by
  unfold XDF1699_5 XDF1699_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_6 : Q.Le XDF1699_6 (LwS gDF1699 (UDF1699.drop 1501) (LDF1699.drop 1501) (ADF1699.drop 1501) 1501 250 XDF1699_5) := by
  unfold XDF1699_6 XDF1699_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_7 : Q.Le XDF1699_7 (LwS gDF1699 (UDF1699.drop 1751) (LDF1699.drop 1751) (ADF1699.drop 1751) 1751 250 XDF1699_6) := by
  unfold XDF1699_7 XDF1699_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_8 : Q.Le XDF1699_8 (LwS gDF1699 (UDF1699.drop 2001) (LDF1699.drop 2001) (ADF1699.drop 2001) 2001 250 XDF1699_7) := by
  unfold XDF1699_8 XDF1699_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_9 : Q.Le XDF1699_9 (LwS gDF1699 (UDF1699.drop 2251) (LDF1699.drop 2251) (ADF1699.drop 2251) 2251 250 XDF1699_8) := by
  unfold XDF1699_9 XDF1699_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_10 : Q.Le XDF1699_10 (LwS gDF1699 (UDF1699.drop 2501) (LDF1699.drop 2501) (ADF1699.drop 2501) 2501 250 XDF1699_9) := by
  unfold XDF1699_10 XDF1699_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_11 : Q.Le XDF1699_11 (LwS gDF1699 (UDF1699.drop 2751) (LDF1699.drop 2751) (ADF1699.drop 2751) 2751 250 XDF1699_10) := by
  unfold XDF1699_11 XDF1699_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_12 : Q.Le XDF1699_12 (LwS gDF1699 (UDF1699.drop 3001) (LDF1699.drop 3001) (ADF1699.drop 3001) 3001 250 XDF1699_11) := by
  unfold XDF1699_12 XDF1699_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_13 : Q.Le XDF1699_13 (LwS gDF1699 (UDF1699.drop 3251) (LDF1699.drop 3251) (ADF1699.drop 3251) 3251 250 XDF1699_12) := by
  unfold XDF1699_13 XDF1699_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_14 : Q.Le XDF1699_14 (LwS gDF1699 (UDF1699.drop 3501) (LDF1699.drop 3501) (ADF1699.drop 3501) 3501 250 XDF1699_13) := by
  unfold XDF1699_14 XDF1699_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_15 : Q.Le XDF1699_15 (LwS gDF1699 (UDF1699.drop 3751) (LDF1699.drop 3751) (ADF1699.drop 3751) 3751 250 XDF1699_14) := by
  unfold XDF1699_15 XDF1699_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_16 : Q.Le XDF1699_16 (LwS gDF1699 (UDF1699.drop 4001) (LDF1699.drop 4001) (ADF1699.drop 4001) 4001 250 XDF1699_15) := by
  unfold XDF1699_16 XDF1699_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_17 : Q.Le XDF1699_17 (LwS gDF1699 (UDF1699.drop 4251) (LDF1699.drop 4251) (ADF1699.drop 4251) 4251 250 XDF1699_16) := by
  unfold XDF1699_17 XDF1699_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_18 : Q.Le XDF1699_18 (LwS gDF1699 (UDF1699.drop 4501) (LDF1699.drop 4501) (ADF1699.drop 4501) 4501 250 XDF1699_17) := by
  unfold XDF1699_18 XDF1699_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_19 : Q.Le XDF1699_19 (LwS gDF1699 (UDF1699.drop 4751) (LDF1699.drop 4751) (ADF1699.drop 4751) 4751 250 XDF1699_18) := by
  unfold XDF1699_19 XDF1699_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_20 : Q.Le XDF1699_20 (LwS gDF1699 (UDF1699.drop 5001) (LDF1699.drop 5001) (ADF1699.drop 5001) 5001 250 XDF1699_19) := by
  unfold XDF1699_20 XDF1699_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_21 : Q.Le XDF1699_21 (LwS gDF1699 (UDF1699.drop 5251) (LDF1699.drop 5251) (ADF1699.drop 5251) 5251 250 XDF1699_20) := by
  unfold XDF1699_21 XDF1699_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_22 : Q.Le XDF1699_22 (LwS gDF1699 (UDF1699.drop 5501) (LDF1699.drop 5501) (ADF1699.drop 5501) 5501 250 XDF1699_21) := by
  unfold XDF1699_22 XDF1699_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_23 : Q.Le XDF1699_23 (LwS gDF1699 (UDF1699.drop 5751) (LDF1699.drop 5751) (ADF1699.drop 5751) 5751 250 XDF1699_22) := by
  unfold XDF1699_23 XDF1699_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1699_24 : Q.Le XDF1699_24 (LwS gDF1699 (UDF1699.drop 6001) (LDF1699.drop 6001) (ADF1699.drop 6001) 6001 116 XDF1699_23) := by
  unfold XDF1699_24 XDF1699_23; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
