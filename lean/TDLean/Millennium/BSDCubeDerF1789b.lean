/-
  TDLean.Millennium.BSDCubeDerF1789b -- kernel checks `tUDF1789_0` … `lwFDF1789_19` of `BSDCubeDerF1789` (generated; see `BSDCubeDerF1789`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1789a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1789_0 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (0 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1789_1 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (400 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1789_2 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (800 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1789_3 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (1200 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1789_4 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (1600 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1789_5 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (2000 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_6 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (2400 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_7 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (2800 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_8 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (3200 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_9 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (3600 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_10 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (4000 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_11 : ∀ i, i < 400 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (4400 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1789_12 : ∀ i, i < 30 → PU2 gDF1789 (rr 99883013 116986) 1000000 UDF1789 (4800 + i) :=
  chkU2_ok gDF1789 (rr 99883013 116986) 1000000 UDF1789 30 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_0 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (0 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1789_1 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (400 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1789_2 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (800 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1789_3 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (1200 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1789_4 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (1600 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1789_5 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (2000 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_6 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (2400 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_7 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (2800 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_8 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (3200 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_9 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (3600 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_10 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (4000 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000)) && decide (Q.Le 0 (pwQ e0DF1789 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_11 : ∀ i, i < 400 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (4400 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000)) && decide (Q.Le 0 (pwQ e0DF1789 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1789_12 : ∀ i, i < 30 → PL2 gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 (4800 + i) :=
  chkL2_ok gDF1789 (rr 99883013 116986) e0DF1789 1000000 LDF1789 30 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99883013 116986) 2000)) && decide (Q.Le 0 (pwQ e0DF1789 2000)) && decide (Q.Le 0 (pwQ (rr 99883013 116986) 4000)) && decide (Q.Le 0 (pwQ e0DF1789 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1789_0 : ∀ m, m < 2000 → TbOKF (4 * (-21603517 : ℤ) + 1) trDF1789 stDF1789 pdDF1789 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1789_1 : ∀ i, i < 2000 → TbOKF (4 * (-21603517 : ℤ) + 1) trDF1789 stDF1789 pdDF1789 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1789_2 : ∀ i, i < 831 → TbOKF (4 * (-21603517 : ℤ) + 1) trDF1789 stDF1789 pdDF1789 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1789_0 : Q.Le XDF1789_0 (LwE gDF1789 UDF1789 LDF1789 ADF1789 250) := by unfold XDF1789_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_1 : Q.Le XDF1789_1 (LwS gDF1789 (UDF1789.drop 251) (LDF1789.drop 251) (ADF1789.drop 251) 251 250 XDF1789_0) := by
  unfold XDF1789_1 XDF1789_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_2 : Q.Le XDF1789_2 (LwS gDF1789 (UDF1789.drop 501) (LDF1789.drop 501) (ADF1789.drop 501) 501 250 XDF1789_1) := by
  unfold XDF1789_2 XDF1789_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_3 : Q.Le XDF1789_3 (LwS gDF1789 (UDF1789.drop 751) (LDF1789.drop 751) (ADF1789.drop 751) 751 250 XDF1789_2) := by
  unfold XDF1789_3 XDF1789_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_4 : Q.Le XDF1789_4 (LwS gDF1789 (UDF1789.drop 1001) (LDF1789.drop 1001) (ADF1789.drop 1001) 1001 250 XDF1789_3) := by
  unfold XDF1789_4 XDF1789_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_5 : Q.Le XDF1789_5 (LwS gDF1789 (UDF1789.drop 1251) (LDF1789.drop 1251) (ADF1789.drop 1251) 1251 250 XDF1789_4) := by
  unfold XDF1789_5 XDF1789_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_6 : Q.Le XDF1789_6 (LwS gDF1789 (UDF1789.drop 1501) (LDF1789.drop 1501) (ADF1789.drop 1501) 1501 250 XDF1789_5) := by
  unfold XDF1789_6 XDF1789_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_7 : Q.Le XDF1789_7 (LwS gDF1789 (UDF1789.drop 1751) (LDF1789.drop 1751) (ADF1789.drop 1751) 1751 250 XDF1789_6) := by
  unfold XDF1789_7 XDF1789_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_8 : Q.Le XDF1789_8 (LwS gDF1789 (UDF1789.drop 2001) (LDF1789.drop 2001) (ADF1789.drop 2001) 2001 250 XDF1789_7) := by
  unfold XDF1789_8 XDF1789_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_9 : Q.Le XDF1789_9 (LwS gDF1789 (UDF1789.drop 2251) (LDF1789.drop 2251) (ADF1789.drop 2251) 2251 250 XDF1789_8) := by
  unfold XDF1789_9 XDF1789_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_10 : Q.Le XDF1789_10 (LwS gDF1789 (UDF1789.drop 2501) (LDF1789.drop 2501) (ADF1789.drop 2501) 2501 250 XDF1789_9) := by
  unfold XDF1789_10 XDF1789_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_11 : Q.Le XDF1789_11 (LwS gDF1789 (UDF1789.drop 2751) (LDF1789.drop 2751) (ADF1789.drop 2751) 2751 250 XDF1789_10) := by
  unfold XDF1789_11 XDF1789_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_12 : Q.Le XDF1789_12 (LwS gDF1789 (UDF1789.drop 3001) (LDF1789.drop 3001) (ADF1789.drop 3001) 3001 250 XDF1789_11) := by
  unfold XDF1789_12 XDF1789_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_13 : Q.Le XDF1789_13 (LwS gDF1789 (UDF1789.drop 3251) (LDF1789.drop 3251) (ADF1789.drop 3251) 3251 250 XDF1789_12) := by
  unfold XDF1789_13 XDF1789_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_14 : Q.Le XDF1789_14 (LwS gDF1789 (UDF1789.drop 3501) (LDF1789.drop 3501) (ADF1789.drop 3501) 3501 250 XDF1789_13) := by
  unfold XDF1789_14 XDF1789_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_15 : Q.Le XDF1789_15 (LwS gDF1789 (UDF1789.drop 3751) (LDF1789.drop 3751) (ADF1789.drop 3751) 3751 250 XDF1789_14) := by
  unfold XDF1789_15 XDF1789_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_16 : Q.Le XDF1789_16 (LwS gDF1789 (UDF1789.drop 4001) (LDF1789.drop 4001) (ADF1789.drop 4001) 4001 250 XDF1789_15) := by
  unfold XDF1789_16 XDF1789_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_17 : Q.Le XDF1789_17 (LwS gDF1789 (UDF1789.drop 4251) (LDF1789.drop 4251) (ADF1789.drop 4251) 4251 250 XDF1789_16) := by
  unfold XDF1789_17 XDF1789_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_18 : Q.Le XDF1789_18 (LwS gDF1789 (UDF1789.drop 4501) (LDF1789.drop 4501) (ADF1789.drop 4501) 4501 250 XDF1789_17) := by
  unfold XDF1789_18 XDF1789_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1789_19 : Q.Le XDF1789_19 (LwS gDF1789 (UDF1789.drop 4751) (LDF1789.drop 4751) (ADF1789.drop 4751) 4751 80 XDF1789_18) := by
  unfold XDF1789_19 XDF1789_18; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
