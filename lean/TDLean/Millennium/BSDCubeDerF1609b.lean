/-
  TDLean.Millennium.BSDCubeDerF1609b -- kernel checks `tUDF1609_0` … `lwFDF1609_21` of `BSDCubeDerF1609` (generated; see `BSDCubeDerF1609`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1609a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1609_0 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (0 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1609_1 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (400 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1609_2 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (800 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1609_3 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (1200 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1609_4 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (1600 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1609_5 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (2000 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_6 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (2400 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_7 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (2800 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_8 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (3200 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_9 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (3600 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_10 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (4000 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_11 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (4400 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_12 : ∀ i, i < 400 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (4800 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1609_13 : ∀ i, i < 109 → PU2 gDF1609 (rr 99870035 129964) 1000000 UDF1609 (5200 + i) :=
  chkU2_ok gDF1609 (rr 99870035 129964) 1000000 UDF1609 109 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_0 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (0 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1609_1 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (400 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1609_2 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (800 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1609_3 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (1200 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1609_4 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (1600 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1609_5 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (2000 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_6 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (2400 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_7 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (2800 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_8 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (3200 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_9 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (3600 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_10 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (4000 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000)) && decide (Q.Le 0 (pwQ e0DF1609 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_11 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (4400 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000)) && decide (Q.Le 0 (pwQ e0DF1609 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_12 : ∀ i, i < 400 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (4800 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000)) && decide (Q.Le 0 (pwQ e0DF1609 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1609_13 : ∀ i, i < 109 → PL2 gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 (5200 + i) :=
  chkL2_ok gDF1609 (rr 99870035 129964) e0DF1609 1000000 LDF1609 109 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99870035 129964) 2000)) && decide (Q.Le 0 (pwQ e0DF1609 2000)) && decide (Q.Le 0 (pwQ (rr 99870035 129964) 4000)) && decide (Q.Le 0 (pwQ e0DF1609 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1609_0 : ∀ m, m < 2000 → TbOKF (4 * (-17474947 : ℤ) + 1) trDF1609 stDF1609 pdDF1609 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1609_1 : ∀ i, i < 2000 → TbOKF (4 * (-17474947 : ℤ) + 1) trDF1609 stDF1609 pdDF1609 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1609_2 : ∀ i, i < 1310 → TbOKF (4 * (-17474947 : ℤ) + 1) trDF1609 stDF1609 pdDF1609 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1609_0 : Q.Le XDF1609_0 (LwE gDF1609 UDF1609 LDF1609 ADF1609 250) := by unfold XDF1609_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_1 : Q.Le XDF1609_1 (LwS gDF1609 (UDF1609.drop 251) (LDF1609.drop 251) (ADF1609.drop 251) 251 250 XDF1609_0) := by
  unfold XDF1609_1 XDF1609_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_2 : Q.Le XDF1609_2 (LwS gDF1609 (UDF1609.drop 501) (LDF1609.drop 501) (ADF1609.drop 501) 501 250 XDF1609_1) := by
  unfold XDF1609_2 XDF1609_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_3 : Q.Le XDF1609_3 (LwS gDF1609 (UDF1609.drop 751) (LDF1609.drop 751) (ADF1609.drop 751) 751 250 XDF1609_2) := by
  unfold XDF1609_3 XDF1609_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_4 : Q.Le XDF1609_4 (LwS gDF1609 (UDF1609.drop 1001) (LDF1609.drop 1001) (ADF1609.drop 1001) 1001 250 XDF1609_3) := by
  unfold XDF1609_4 XDF1609_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_5 : Q.Le XDF1609_5 (LwS gDF1609 (UDF1609.drop 1251) (LDF1609.drop 1251) (ADF1609.drop 1251) 1251 250 XDF1609_4) := by
  unfold XDF1609_5 XDF1609_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_6 : Q.Le XDF1609_6 (LwS gDF1609 (UDF1609.drop 1501) (LDF1609.drop 1501) (ADF1609.drop 1501) 1501 250 XDF1609_5) := by
  unfold XDF1609_6 XDF1609_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_7 : Q.Le XDF1609_7 (LwS gDF1609 (UDF1609.drop 1751) (LDF1609.drop 1751) (ADF1609.drop 1751) 1751 250 XDF1609_6) := by
  unfold XDF1609_7 XDF1609_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_8 : Q.Le XDF1609_8 (LwS gDF1609 (UDF1609.drop 2001) (LDF1609.drop 2001) (ADF1609.drop 2001) 2001 250 XDF1609_7) := by
  unfold XDF1609_8 XDF1609_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_9 : Q.Le XDF1609_9 (LwS gDF1609 (UDF1609.drop 2251) (LDF1609.drop 2251) (ADF1609.drop 2251) 2251 250 XDF1609_8) := by
  unfold XDF1609_9 XDF1609_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_10 : Q.Le XDF1609_10 (LwS gDF1609 (UDF1609.drop 2501) (LDF1609.drop 2501) (ADF1609.drop 2501) 2501 250 XDF1609_9) := by
  unfold XDF1609_10 XDF1609_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_11 : Q.Le XDF1609_11 (LwS gDF1609 (UDF1609.drop 2751) (LDF1609.drop 2751) (ADF1609.drop 2751) 2751 250 XDF1609_10) := by
  unfold XDF1609_11 XDF1609_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_12 : Q.Le XDF1609_12 (LwS gDF1609 (UDF1609.drop 3001) (LDF1609.drop 3001) (ADF1609.drop 3001) 3001 250 XDF1609_11) := by
  unfold XDF1609_12 XDF1609_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_13 : Q.Le XDF1609_13 (LwS gDF1609 (UDF1609.drop 3251) (LDF1609.drop 3251) (ADF1609.drop 3251) 3251 250 XDF1609_12) := by
  unfold XDF1609_13 XDF1609_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_14 : Q.Le XDF1609_14 (LwS gDF1609 (UDF1609.drop 3501) (LDF1609.drop 3501) (ADF1609.drop 3501) 3501 250 XDF1609_13) := by
  unfold XDF1609_14 XDF1609_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_15 : Q.Le XDF1609_15 (LwS gDF1609 (UDF1609.drop 3751) (LDF1609.drop 3751) (ADF1609.drop 3751) 3751 250 XDF1609_14) := by
  unfold XDF1609_15 XDF1609_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_16 : Q.Le XDF1609_16 (LwS gDF1609 (UDF1609.drop 4001) (LDF1609.drop 4001) (ADF1609.drop 4001) 4001 250 XDF1609_15) := by
  unfold XDF1609_16 XDF1609_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_17 : Q.Le XDF1609_17 (LwS gDF1609 (UDF1609.drop 4251) (LDF1609.drop 4251) (ADF1609.drop 4251) 4251 250 XDF1609_16) := by
  unfold XDF1609_17 XDF1609_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_18 : Q.Le XDF1609_18 (LwS gDF1609 (UDF1609.drop 4501) (LDF1609.drop 4501) (ADF1609.drop 4501) 4501 250 XDF1609_17) := by
  unfold XDF1609_18 XDF1609_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_19 : Q.Le XDF1609_19 (LwS gDF1609 (UDF1609.drop 4751) (LDF1609.drop 4751) (ADF1609.drop 4751) 4751 250 XDF1609_18) := by
  unfold XDF1609_19 XDF1609_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_20 : Q.Le XDF1609_20 (LwS gDF1609 (UDF1609.drop 5001) (LDF1609.drop 5001) (ADF1609.drop 5001) 5001 250 XDF1609_19) := by
  unfold XDF1609_20 XDF1609_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1609_21 : Q.Le XDF1609_21 (LwS gDF1609 (UDF1609.drop 5251) (LDF1609.drop 5251) (ADF1609.drop 5251) 5251 59 XDF1609_20) := by
  unfold XDF1609_21 XDF1609_20; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
