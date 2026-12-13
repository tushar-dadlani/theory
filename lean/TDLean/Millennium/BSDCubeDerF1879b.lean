/-
  TDLean.Millennium.BSDCubeDerF1879b -- kernel checks `tUDF1879_0` … `lwFDF1879_22` of `BSDCubeDerF1879` (generated; see `BSDCubeDerF1879`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1879a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1879_0 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (0 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1879_1 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (400 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1879_2 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (800 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1879_3 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (1200 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1879_4 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (1600 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1879_5 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (2000 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_6 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (2400 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_7 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (2800 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_8 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (3200 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_9 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (3600 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_10 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (4000 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_11 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (4400 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_12 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (4800 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_13 : ∀ i, i < 400 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (5200 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1879_14 : ∀ i, i < 36 → PU2 gDF1879 (rr 99888670 111329) 1000000 UDF1879 (5600 + i) :=
  chkU2_ok gDF1879 (rr 99888670 111329) 1000000 UDF1879 36 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_0 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (0 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1879_1 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (400 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1879_2 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (800 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1879_3 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (1200 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1879_4 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (1600 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1879_5 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (2000 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_6 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (2400 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_7 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (2800 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_8 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (3200 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_9 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (3600 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_10 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (4000 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000)) && decide (Q.Le 0 (pwQ e0DF1879 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_11 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (4400 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000)) && decide (Q.Le 0 (pwQ e0DF1879 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_12 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (4800 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000)) && decide (Q.Le 0 (pwQ e0DF1879 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_13 : ∀ i, i < 400 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (5200 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000)) && decide (Q.Le 0 (pwQ e0DF1879 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1879_14 : ∀ i, i < 36 → PL2 gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 (5600 + i) :=
  chkL2_ok gDF1879 (rr 99888670 111329) e0DF1879 1000000 LDF1879 36 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99888670 111329) 2000)) && decide (Q.Le 0 (pwQ e0DF1879 2000)) && decide (Q.Le 0 (pwQ (rr 99888670 111329) 4000)) && decide (Q.Le 0 (pwQ e0DF1879 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1879_0 : ∀ m, m < 2000 → TbOKF (4 * (-23831827 : ℤ) + 1) trDF1879 stDF1879 pdDF1879 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1879_1 : ∀ i, i < 2000 → TbOKF (4 * (-23831827 : ℤ) + 1) trDF1879 stDF1879 pdDF1879 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1879_2 : ∀ i, i < 1637 → TbOKF (4 * (-23831827 : ℤ) + 1) trDF1879 stDF1879 pdDF1879 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1879_0 : Q.Le XDF1879_0 (LwE gDF1879 UDF1879 LDF1879 ADF1879 250) := by unfold XDF1879_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_1 : Q.Le XDF1879_1 (LwS gDF1879 (UDF1879.drop 251) (LDF1879.drop 251) (ADF1879.drop 251) 251 250 XDF1879_0) := by
  unfold XDF1879_1 XDF1879_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_2 : Q.Le XDF1879_2 (LwS gDF1879 (UDF1879.drop 501) (LDF1879.drop 501) (ADF1879.drop 501) 501 250 XDF1879_1) := by
  unfold XDF1879_2 XDF1879_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_3 : Q.Le XDF1879_3 (LwS gDF1879 (UDF1879.drop 751) (LDF1879.drop 751) (ADF1879.drop 751) 751 250 XDF1879_2) := by
  unfold XDF1879_3 XDF1879_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_4 : Q.Le XDF1879_4 (LwS gDF1879 (UDF1879.drop 1001) (LDF1879.drop 1001) (ADF1879.drop 1001) 1001 250 XDF1879_3) := by
  unfold XDF1879_4 XDF1879_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_5 : Q.Le XDF1879_5 (LwS gDF1879 (UDF1879.drop 1251) (LDF1879.drop 1251) (ADF1879.drop 1251) 1251 250 XDF1879_4) := by
  unfold XDF1879_5 XDF1879_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_6 : Q.Le XDF1879_6 (LwS gDF1879 (UDF1879.drop 1501) (LDF1879.drop 1501) (ADF1879.drop 1501) 1501 250 XDF1879_5) := by
  unfold XDF1879_6 XDF1879_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_7 : Q.Le XDF1879_7 (LwS gDF1879 (UDF1879.drop 1751) (LDF1879.drop 1751) (ADF1879.drop 1751) 1751 250 XDF1879_6) := by
  unfold XDF1879_7 XDF1879_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_8 : Q.Le XDF1879_8 (LwS gDF1879 (UDF1879.drop 2001) (LDF1879.drop 2001) (ADF1879.drop 2001) 2001 250 XDF1879_7) := by
  unfold XDF1879_8 XDF1879_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_9 : Q.Le XDF1879_9 (LwS gDF1879 (UDF1879.drop 2251) (LDF1879.drop 2251) (ADF1879.drop 2251) 2251 250 XDF1879_8) := by
  unfold XDF1879_9 XDF1879_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_10 : Q.Le XDF1879_10 (LwS gDF1879 (UDF1879.drop 2501) (LDF1879.drop 2501) (ADF1879.drop 2501) 2501 250 XDF1879_9) := by
  unfold XDF1879_10 XDF1879_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_11 : Q.Le XDF1879_11 (LwS gDF1879 (UDF1879.drop 2751) (LDF1879.drop 2751) (ADF1879.drop 2751) 2751 250 XDF1879_10) := by
  unfold XDF1879_11 XDF1879_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_12 : Q.Le XDF1879_12 (LwS gDF1879 (UDF1879.drop 3001) (LDF1879.drop 3001) (ADF1879.drop 3001) 3001 250 XDF1879_11) := by
  unfold XDF1879_12 XDF1879_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_13 : Q.Le XDF1879_13 (LwS gDF1879 (UDF1879.drop 3251) (LDF1879.drop 3251) (ADF1879.drop 3251) 3251 250 XDF1879_12) := by
  unfold XDF1879_13 XDF1879_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_14 : Q.Le XDF1879_14 (LwS gDF1879 (UDF1879.drop 3501) (LDF1879.drop 3501) (ADF1879.drop 3501) 3501 250 XDF1879_13) := by
  unfold XDF1879_14 XDF1879_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_15 : Q.Le XDF1879_15 (LwS gDF1879 (UDF1879.drop 3751) (LDF1879.drop 3751) (ADF1879.drop 3751) 3751 250 XDF1879_14) := by
  unfold XDF1879_15 XDF1879_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_16 : Q.Le XDF1879_16 (LwS gDF1879 (UDF1879.drop 4001) (LDF1879.drop 4001) (ADF1879.drop 4001) 4001 250 XDF1879_15) := by
  unfold XDF1879_16 XDF1879_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_17 : Q.Le XDF1879_17 (LwS gDF1879 (UDF1879.drop 4251) (LDF1879.drop 4251) (ADF1879.drop 4251) 4251 250 XDF1879_16) := by
  unfold XDF1879_17 XDF1879_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_18 : Q.Le XDF1879_18 (LwS gDF1879 (UDF1879.drop 4501) (LDF1879.drop 4501) (ADF1879.drop 4501) 4501 250 XDF1879_17) := by
  unfold XDF1879_18 XDF1879_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_19 : Q.Le XDF1879_19 (LwS gDF1879 (UDF1879.drop 4751) (LDF1879.drop 4751) (ADF1879.drop 4751) 4751 250 XDF1879_18) := by
  unfold XDF1879_19 XDF1879_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_20 : Q.Le XDF1879_20 (LwS gDF1879 (UDF1879.drop 5001) (LDF1879.drop 5001) (ADF1879.drop 5001) 5001 250 XDF1879_19) := by
  unfold XDF1879_20 XDF1879_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_21 : Q.Le XDF1879_21 (LwS gDF1879 (UDF1879.drop 5251) (LDF1879.drop 5251) (ADF1879.drop 5251) 5251 250 XDF1879_20) := by
  unfold XDF1879_21 XDF1879_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1879_22 : Q.Le XDF1879_22 (LwS gDF1879 (UDF1879.drop 5501) (LDF1879.drop 5501) (ADF1879.drop 5501) 5501 136 XDF1879_21) := by
  unfold XDF1879_22 XDF1879_21; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
