/-
  TDLean.Millennium.BSDCubeDerF1627b -- kernel checks `tUDF1627_0` … `lwFDF1627_19` of `BSDCubeDerF1627` (generated; see `BSDCubeDerF1627`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1627a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1627_0 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (0 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1627_1 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (400 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1627_2 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (800 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1627_3 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (1200 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1627_4 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (1600 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1627_5 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (2000 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_6 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (2400 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_7 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (2800 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_8 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (3200 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_9 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (3600 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_10 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (4000 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_11 : ∀ i, i < 400 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (4400 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1627_12 : ∀ i, i < 80 → PU2 gDF1627 (rr 99871477 128522) 1000000 UDF1627 (4800 + i) :=
  chkU2_ok gDF1627 (rr 99871477 128522) 1000000 UDF1627 80 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_0 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (0 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1627_1 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (400 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1627_2 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (800 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1627_3 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (1200 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1627_4 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (1600 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1627_5 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (2000 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_6 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (2400 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_7 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (2800 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_8 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (3200 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_9 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (3600 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_10 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (4000 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000)) && decide (Q.Le 0 (pwQ e0DF1627 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_11 : ∀ i, i < 400 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (4400 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000)) && decide (Q.Le 0 (pwQ e0DF1627 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1627_12 : ∀ i, i < 80 → PL2 gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 (4800 + i) :=
  chkL2_ok gDF1627 (rr 99871477 128522) e0DF1627 1000000 LDF1627 80 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99871477 128522) 2000)) && decide (Q.Le 0 (pwQ e0DF1627 2000)) && decide (Q.Le 0 (pwQ (rr 99871477 128522) 4000)) && decide (Q.Le 0 (pwQ e0DF1627 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1627_0 : ∀ m, m < 2000 → TbOKF (4 * (-17868121 : ℤ) + 1) trDF1627 stDF1627 pdDF1627 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1627_1 : ∀ i, i < 2000 → TbOKF (4 * (-17868121 : ℤ) + 1) trDF1627 stDF1627 pdDF1627 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1627_2 : ∀ i, i < 881 → TbOKF (4 * (-17868121 : ℤ) + 1) trDF1627 stDF1627 pdDF1627 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1627_0 : Q.Le XDF1627_0 (LwE gDF1627 UDF1627 LDF1627 ADF1627 250) := by unfold XDF1627_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_1 : Q.Le XDF1627_1 (LwS gDF1627 (UDF1627.drop 251) (LDF1627.drop 251) (ADF1627.drop 251) 251 250 XDF1627_0) := by
  unfold XDF1627_1 XDF1627_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_2 : Q.Le XDF1627_2 (LwS gDF1627 (UDF1627.drop 501) (LDF1627.drop 501) (ADF1627.drop 501) 501 250 XDF1627_1) := by
  unfold XDF1627_2 XDF1627_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_3 : Q.Le XDF1627_3 (LwS gDF1627 (UDF1627.drop 751) (LDF1627.drop 751) (ADF1627.drop 751) 751 250 XDF1627_2) := by
  unfold XDF1627_3 XDF1627_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_4 : Q.Le XDF1627_4 (LwS gDF1627 (UDF1627.drop 1001) (LDF1627.drop 1001) (ADF1627.drop 1001) 1001 250 XDF1627_3) := by
  unfold XDF1627_4 XDF1627_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_5 : Q.Le XDF1627_5 (LwS gDF1627 (UDF1627.drop 1251) (LDF1627.drop 1251) (ADF1627.drop 1251) 1251 250 XDF1627_4) := by
  unfold XDF1627_5 XDF1627_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_6 : Q.Le XDF1627_6 (LwS gDF1627 (UDF1627.drop 1501) (LDF1627.drop 1501) (ADF1627.drop 1501) 1501 250 XDF1627_5) := by
  unfold XDF1627_6 XDF1627_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_7 : Q.Le XDF1627_7 (LwS gDF1627 (UDF1627.drop 1751) (LDF1627.drop 1751) (ADF1627.drop 1751) 1751 250 XDF1627_6) := by
  unfold XDF1627_7 XDF1627_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_8 : Q.Le XDF1627_8 (LwS gDF1627 (UDF1627.drop 2001) (LDF1627.drop 2001) (ADF1627.drop 2001) 2001 250 XDF1627_7) := by
  unfold XDF1627_8 XDF1627_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_9 : Q.Le XDF1627_9 (LwS gDF1627 (UDF1627.drop 2251) (LDF1627.drop 2251) (ADF1627.drop 2251) 2251 250 XDF1627_8) := by
  unfold XDF1627_9 XDF1627_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_10 : Q.Le XDF1627_10 (LwS gDF1627 (UDF1627.drop 2501) (LDF1627.drop 2501) (ADF1627.drop 2501) 2501 250 XDF1627_9) := by
  unfold XDF1627_10 XDF1627_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_11 : Q.Le XDF1627_11 (LwS gDF1627 (UDF1627.drop 2751) (LDF1627.drop 2751) (ADF1627.drop 2751) 2751 250 XDF1627_10) := by
  unfold XDF1627_11 XDF1627_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_12 : Q.Le XDF1627_12 (LwS gDF1627 (UDF1627.drop 3001) (LDF1627.drop 3001) (ADF1627.drop 3001) 3001 250 XDF1627_11) := by
  unfold XDF1627_12 XDF1627_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_13 : Q.Le XDF1627_13 (LwS gDF1627 (UDF1627.drop 3251) (LDF1627.drop 3251) (ADF1627.drop 3251) 3251 250 XDF1627_12) := by
  unfold XDF1627_13 XDF1627_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_14 : Q.Le XDF1627_14 (LwS gDF1627 (UDF1627.drop 3501) (LDF1627.drop 3501) (ADF1627.drop 3501) 3501 250 XDF1627_13) := by
  unfold XDF1627_14 XDF1627_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_15 : Q.Le XDF1627_15 (LwS gDF1627 (UDF1627.drop 3751) (LDF1627.drop 3751) (ADF1627.drop 3751) 3751 250 XDF1627_14) := by
  unfold XDF1627_15 XDF1627_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_16 : Q.Le XDF1627_16 (LwS gDF1627 (UDF1627.drop 4001) (LDF1627.drop 4001) (ADF1627.drop 4001) 4001 250 XDF1627_15) := by
  unfold XDF1627_16 XDF1627_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_17 : Q.Le XDF1627_17 (LwS gDF1627 (UDF1627.drop 4251) (LDF1627.drop 4251) (ADF1627.drop 4251) 4251 250 XDF1627_16) := by
  unfold XDF1627_17 XDF1627_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_18 : Q.Le XDF1627_18 (LwS gDF1627 (UDF1627.drop 4501) (LDF1627.drop 4501) (ADF1627.drop 4501) 4501 250 XDF1627_17) := by
  unfold XDF1627_18 XDF1627_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1627_19 : Q.Le XDF1627_19 (LwS gDF1627 (UDF1627.drop 4751) (LDF1627.drop 4751) (ADF1627.drop 4751) 4751 130 XDF1627_18) := by
  unfold XDF1627_19 XDF1627_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
