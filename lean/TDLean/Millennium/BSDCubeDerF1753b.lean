/-
  TDLean.Millennium.BSDCubeDerF1753b -- kernel checks `tUDF1753_0` … `lwFDF1753_18` of `BSDCubeDerF1753` (generated; see `BSDCubeDerF1753`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1753a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1753_0 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (0 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1753_1 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (400 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1753_2 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (800 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1753_3 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (1200 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1753_4 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (1600 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1753_5 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (2000 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_6 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (2400 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_7 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (2800 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_8 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (3200 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_9 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (3600 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_10 : ∀ i, i < 400 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (4000 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ (rr 99880683 119316) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1753_11 : ∀ i, i < 333 → PU2 gDF1753 (rr 99880683 119316) 1000000 UDF1753 (4400 + i) :=
  chkU2_ok gDF1753 (rr 99880683 119316) 1000000 UDF1753 333 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ (rr 99880683 119316) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_0 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (0 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1753_1 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (400 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1753_2 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (800 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1753_3 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (1200 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1753_4 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (1600 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1753_5 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (2000 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_6 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (2400 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_7 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (2800 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_8 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (3200 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_9 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (3600 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_10 : ∀ i, i < 400 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (4000 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000)) && decide (Q.Le 0 (pwQ (rr 99880683 119316) 4000)) && decide (Q.Le 0 (pwQ e0DF1753 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1753_11 : ∀ i, i < 333 → PL2 gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 (4400 + i) :=
  chkL2_ok gDF1753 (rr 99880683 119316) e0DF1753 1000000 LDF1753 333 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99880683 119316) 2000)) && decide (Q.Le 0 (pwQ e0DF1753 2000)) && decide (Q.Le 0 (pwQ (rr 99880683 119316) 4000)) && decide (Q.Le 0 (pwQ e0DF1753 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1753_0 : ∀ m, m < 2000 → TbOKF (4 * (-20742811 : ℤ) + 1) trDF1753 stDF1753 pdDF1753 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1753_1 : ∀ i, i < 2000 → TbOKF (4 * (-20742811 : ℤ) + 1) trDF1753 stDF1753 pdDF1753 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1753_2 : ∀ i, i < 734 → TbOKF (4 * (-20742811 : ℤ) + 1) trDF1753 stDF1753 pdDF1753 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1753_0 : Q.Le XDF1753_0 (LwE gDF1753 UDF1753 LDF1753 ADF1753 250) := by unfold XDF1753_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_1 : Q.Le XDF1753_1 (LwS gDF1753 (UDF1753.drop 251) (LDF1753.drop 251) (ADF1753.drop 251) 251 250 XDF1753_0) := by
  unfold XDF1753_1 XDF1753_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_2 : Q.Le XDF1753_2 (LwS gDF1753 (UDF1753.drop 501) (LDF1753.drop 501) (ADF1753.drop 501) 501 250 XDF1753_1) := by
  unfold XDF1753_2 XDF1753_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_3 : Q.Le XDF1753_3 (LwS gDF1753 (UDF1753.drop 751) (LDF1753.drop 751) (ADF1753.drop 751) 751 250 XDF1753_2) := by
  unfold XDF1753_3 XDF1753_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_4 : Q.Le XDF1753_4 (LwS gDF1753 (UDF1753.drop 1001) (LDF1753.drop 1001) (ADF1753.drop 1001) 1001 250 XDF1753_3) := by
  unfold XDF1753_4 XDF1753_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_5 : Q.Le XDF1753_5 (LwS gDF1753 (UDF1753.drop 1251) (LDF1753.drop 1251) (ADF1753.drop 1251) 1251 250 XDF1753_4) := by
  unfold XDF1753_5 XDF1753_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_6 : Q.Le XDF1753_6 (LwS gDF1753 (UDF1753.drop 1501) (LDF1753.drop 1501) (ADF1753.drop 1501) 1501 250 XDF1753_5) := by
  unfold XDF1753_6 XDF1753_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_7 : Q.Le XDF1753_7 (LwS gDF1753 (UDF1753.drop 1751) (LDF1753.drop 1751) (ADF1753.drop 1751) 1751 250 XDF1753_6) := by
  unfold XDF1753_7 XDF1753_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_8 : Q.Le XDF1753_8 (LwS gDF1753 (UDF1753.drop 2001) (LDF1753.drop 2001) (ADF1753.drop 2001) 2001 250 XDF1753_7) := by
  unfold XDF1753_8 XDF1753_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_9 : Q.Le XDF1753_9 (LwS gDF1753 (UDF1753.drop 2251) (LDF1753.drop 2251) (ADF1753.drop 2251) 2251 250 XDF1753_8) := by
  unfold XDF1753_9 XDF1753_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_10 : Q.Le XDF1753_10 (LwS gDF1753 (UDF1753.drop 2501) (LDF1753.drop 2501) (ADF1753.drop 2501) 2501 250 XDF1753_9) := by
  unfold XDF1753_10 XDF1753_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_11 : Q.Le XDF1753_11 (LwS gDF1753 (UDF1753.drop 2751) (LDF1753.drop 2751) (ADF1753.drop 2751) 2751 250 XDF1753_10) := by
  unfold XDF1753_11 XDF1753_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_12 : Q.Le XDF1753_12 (LwS gDF1753 (UDF1753.drop 3001) (LDF1753.drop 3001) (ADF1753.drop 3001) 3001 250 XDF1753_11) := by
  unfold XDF1753_12 XDF1753_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_13 : Q.Le XDF1753_13 (LwS gDF1753 (UDF1753.drop 3251) (LDF1753.drop 3251) (ADF1753.drop 3251) 3251 250 XDF1753_12) := by
  unfold XDF1753_13 XDF1753_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_14 : Q.Le XDF1753_14 (LwS gDF1753 (UDF1753.drop 3501) (LDF1753.drop 3501) (ADF1753.drop 3501) 3501 250 XDF1753_13) := by
  unfold XDF1753_14 XDF1753_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_15 : Q.Le XDF1753_15 (LwS gDF1753 (UDF1753.drop 3751) (LDF1753.drop 3751) (ADF1753.drop 3751) 3751 250 XDF1753_14) := by
  unfold XDF1753_15 XDF1753_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_16 : Q.Le XDF1753_16 (LwS gDF1753 (UDF1753.drop 4001) (LDF1753.drop 4001) (ADF1753.drop 4001) 4001 250 XDF1753_15) := by
  unfold XDF1753_16 XDF1753_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_17 : Q.Le XDF1753_17 (LwS gDF1753 (UDF1753.drop 4251) (LDF1753.drop 4251) (ADF1753.drop 4251) 4251 250 XDF1753_16) := by
  unfold XDF1753_17 XDF1753_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1753_18 : Q.Le XDF1753_18 (LwS gDF1753 (UDF1753.drop 4501) (LDF1753.drop 4501) (ADF1753.drop 4501) 4501 233 XDF1753_17) := by
  unfold XDF1753_18 XDF1753_17; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
