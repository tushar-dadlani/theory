/-
  TDLean.Millennium.BSDCubeDerF1951b -- kernel checks `tUDF1951_0` … `lwFDF1951_25` of `BSDCubeDerF1951` (generated; see `BSDCubeDerF1951`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1951a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1951_0 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (0 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1951_1 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (400 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1951_2 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (800 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1951_3 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (1200 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1951_4 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (1600 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1951_5 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (2000 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_6 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (2400 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_7 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (2800 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_8 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (3200 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_9 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (3600 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_10 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (4000 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_11 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (4400 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_12 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (4800 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_13 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (5200 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_14 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (5600 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_15 : ∀ i, i < 400 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (6000 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1951_16 : ∀ i, i < 38 → PU2 gDF1951 (rr 99892775 107224) 1000000 UDF1951 (6400 + i) :=
  chkU2_ok gDF1951 (rr 99892775 107224) 1000000 UDF1951 38 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_0 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (0 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1951_1 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (400 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1951_2 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (800 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1951_3 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (1200 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1951_4 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (1600 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1951_5 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (2000 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_6 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (2400 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_7 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (2800 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_8 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (3200 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_9 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (3600 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_10 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (4000 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_11 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (4400 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_12 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (4800 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_13 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (5200 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_14 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (5600 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_15 : ∀ i, i < 400 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (6000 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 6000)) && decide (Q.Le 0 (pwQ e0DF1951 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1951_16 : ∀ i, i < 38 → PL2 gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 (6400 + i) :=
  chkL2_ok gDF1951 (rr 99892775 107224) e0DF1951 1000000 LDF1951 38 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892775 107224) 2000)) && decide (Q.Le 0 (pwQ e0DF1951 2000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 4000)) && decide (Q.Le 0 (pwQ e0DF1951 4000)) && decide (Q.Le 0 (pwQ (rr 99892775 107224) 6000)) && decide (Q.Le 0 (pwQ e0DF1951 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1951_0 : ∀ m, m < 2000 → TbOKF (4 * (-25693207 : ℤ) + 1) trDF1951 stDF1951 pdDF1951 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1951_1 : ∀ i, i < 2000 → TbOKF (4 * (-25693207 : ℤ) + 1) trDF1951 stDF1951 pdDF1951 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1951_2 : ∀ i, i < 2000 → TbOKF (4 * (-25693207 : ℤ) + 1) trDF1951 stDF1951 pdDF1951 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1951_3 : ∀ i, i < 439 → TbOKF (4 * (-25693207 : ℤ) + 1) trDF1951 stDF1951 pdDF1951 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1951_0 : Q.Le XDF1951_0 (LwE gDF1951 UDF1951 LDF1951 ADF1951 250) := by unfold XDF1951_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_1 : Q.Le XDF1951_1 (LwS gDF1951 (UDF1951.drop 251) (LDF1951.drop 251) (ADF1951.drop 251) 251 250 XDF1951_0) := by
  unfold XDF1951_1 XDF1951_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_2 : Q.Le XDF1951_2 (LwS gDF1951 (UDF1951.drop 501) (LDF1951.drop 501) (ADF1951.drop 501) 501 250 XDF1951_1) := by
  unfold XDF1951_2 XDF1951_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_3 : Q.Le XDF1951_3 (LwS gDF1951 (UDF1951.drop 751) (LDF1951.drop 751) (ADF1951.drop 751) 751 250 XDF1951_2) := by
  unfold XDF1951_3 XDF1951_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_4 : Q.Le XDF1951_4 (LwS gDF1951 (UDF1951.drop 1001) (LDF1951.drop 1001) (ADF1951.drop 1001) 1001 250 XDF1951_3) := by
  unfold XDF1951_4 XDF1951_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_5 : Q.Le XDF1951_5 (LwS gDF1951 (UDF1951.drop 1251) (LDF1951.drop 1251) (ADF1951.drop 1251) 1251 250 XDF1951_4) := by
  unfold XDF1951_5 XDF1951_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_6 : Q.Le XDF1951_6 (LwS gDF1951 (UDF1951.drop 1501) (LDF1951.drop 1501) (ADF1951.drop 1501) 1501 250 XDF1951_5) := by
  unfold XDF1951_6 XDF1951_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_7 : Q.Le XDF1951_7 (LwS gDF1951 (UDF1951.drop 1751) (LDF1951.drop 1751) (ADF1951.drop 1751) 1751 250 XDF1951_6) := by
  unfold XDF1951_7 XDF1951_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_8 : Q.Le XDF1951_8 (LwS gDF1951 (UDF1951.drop 2001) (LDF1951.drop 2001) (ADF1951.drop 2001) 2001 250 XDF1951_7) := by
  unfold XDF1951_8 XDF1951_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_9 : Q.Le XDF1951_9 (LwS gDF1951 (UDF1951.drop 2251) (LDF1951.drop 2251) (ADF1951.drop 2251) 2251 250 XDF1951_8) := by
  unfold XDF1951_9 XDF1951_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_10 : Q.Le XDF1951_10 (LwS gDF1951 (UDF1951.drop 2501) (LDF1951.drop 2501) (ADF1951.drop 2501) 2501 250 XDF1951_9) := by
  unfold XDF1951_10 XDF1951_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_11 : Q.Le XDF1951_11 (LwS gDF1951 (UDF1951.drop 2751) (LDF1951.drop 2751) (ADF1951.drop 2751) 2751 250 XDF1951_10) := by
  unfold XDF1951_11 XDF1951_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_12 : Q.Le XDF1951_12 (LwS gDF1951 (UDF1951.drop 3001) (LDF1951.drop 3001) (ADF1951.drop 3001) 3001 250 XDF1951_11) := by
  unfold XDF1951_12 XDF1951_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_13 : Q.Le XDF1951_13 (LwS gDF1951 (UDF1951.drop 3251) (LDF1951.drop 3251) (ADF1951.drop 3251) 3251 250 XDF1951_12) := by
  unfold XDF1951_13 XDF1951_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_14 : Q.Le XDF1951_14 (LwS gDF1951 (UDF1951.drop 3501) (LDF1951.drop 3501) (ADF1951.drop 3501) 3501 250 XDF1951_13) := by
  unfold XDF1951_14 XDF1951_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_15 : Q.Le XDF1951_15 (LwS gDF1951 (UDF1951.drop 3751) (LDF1951.drop 3751) (ADF1951.drop 3751) 3751 250 XDF1951_14) := by
  unfold XDF1951_15 XDF1951_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_16 : Q.Le XDF1951_16 (LwS gDF1951 (UDF1951.drop 4001) (LDF1951.drop 4001) (ADF1951.drop 4001) 4001 250 XDF1951_15) := by
  unfold XDF1951_16 XDF1951_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_17 : Q.Le XDF1951_17 (LwS gDF1951 (UDF1951.drop 4251) (LDF1951.drop 4251) (ADF1951.drop 4251) 4251 250 XDF1951_16) := by
  unfold XDF1951_17 XDF1951_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_18 : Q.Le XDF1951_18 (LwS gDF1951 (UDF1951.drop 4501) (LDF1951.drop 4501) (ADF1951.drop 4501) 4501 250 XDF1951_17) := by
  unfold XDF1951_18 XDF1951_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_19 : Q.Le XDF1951_19 (LwS gDF1951 (UDF1951.drop 4751) (LDF1951.drop 4751) (ADF1951.drop 4751) 4751 250 XDF1951_18) := by
  unfold XDF1951_19 XDF1951_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_20 : Q.Le XDF1951_20 (LwS gDF1951 (UDF1951.drop 5001) (LDF1951.drop 5001) (ADF1951.drop 5001) 5001 250 XDF1951_19) := by
  unfold XDF1951_20 XDF1951_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_21 : Q.Le XDF1951_21 (LwS gDF1951 (UDF1951.drop 5251) (LDF1951.drop 5251) (ADF1951.drop 5251) 5251 250 XDF1951_20) := by
  unfold XDF1951_21 XDF1951_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_22 : Q.Le XDF1951_22 (LwS gDF1951 (UDF1951.drop 5501) (LDF1951.drop 5501) (ADF1951.drop 5501) 5501 250 XDF1951_21) := by
  unfold XDF1951_22 XDF1951_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_23 : Q.Le XDF1951_23 (LwS gDF1951 (UDF1951.drop 5751) (LDF1951.drop 5751) (ADF1951.drop 5751) 5751 250 XDF1951_22) := by
  unfold XDF1951_23 XDF1951_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_24 : Q.Le XDF1951_24 (LwS gDF1951 (UDF1951.drop 6001) (LDF1951.drop 6001) (ADF1951.drop 6001) 6001 250 XDF1951_23) := by
  unfold XDF1951_24 XDF1951_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1951_25 : Q.Le XDF1951_25 (LwS gDF1951 (UDF1951.drop 6251) (LDF1951.drop 6251) (ADF1951.drop 6251) 6251 188 XDF1951_24) := by
  unfold XDF1951_25 XDF1951_24; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
