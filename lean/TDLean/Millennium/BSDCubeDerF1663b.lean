/-
  TDLean.Millennium.BSDCubeDerF1663b -- kernel checks `tUDF1663_0` … `lwFDF1663_17` of `BSDCubeDerF1663` (generated; see `BSDCubeDerF1663`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1663a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1663_0 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (0 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1663_1 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (400 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1663_2 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (800 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1663_3 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (1200 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1663_4 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (1600 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1663_5 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (2000 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_6 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (2400 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_7 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (2800 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_8 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (3200 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_9 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (3600 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_10 : ∀ i, i < 400 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (4000 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ (rr 99874250 125749) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1663_11 : ∀ i, i < 90 → PU2 gDF1663 (rr 99874250 125749) 1000000 UDF1663 (4400 + i) :=
  chkU2_ok gDF1663 (rr 99874250 125749) 1000000 UDF1663 90 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ (rr 99874250 125749) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_0 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (0 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1663_1 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (400 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1663_2 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (800 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1663_3 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (1200 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1663_4 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (1600 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1663_5 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (2000 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_6 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (2400 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_7 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (2800 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_8 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (3200 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_9 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (3600 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_10 : ∀ i, i < 400 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (4000 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000)) && decide (Q.Le 0 (pwQ (rr 99874250 125749) 4000)) && decide (Q.Le 0 (pwQ e0DF1663 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1663_11 : ∀ i, i < 90 → PL2 gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 (4400 + i) :=
  chkL2_ok gDF1663 (rr 99874250 125749) e0DF1663 1000000 LDF1663 90 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99874250 125749) 2000)) && decide (Q.Le 0 (pwQ e0DF1663 2000)) && decide (Q.Le 0 (pwQ (rr 99874250 125749) 4000)) && decide (Q.Le 0 (pwQ e0DF1663 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1663_0 : ∀ m, m < 2000 → TbOKF (4 * (-18667591 : ℤ) + 1) trDF1663 stDF1663 pdDF1663 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1663_1 : ∀ i, i < 2000 → TbOKF (4 * (-18667591 : ℤ) + 1) trDF1663 stDF1663 pdDF1663 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1663_2 : ∀ i, i < 491 → TbOKF (4 * (-18667591 : ℤ) + 1) trDF1663 stDF1663 pdDF1663 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1663_0 : Q.Le XDF1663_0 (LwE gDF1663 UDF1663 LDF1663 ADF1663 250) := by unfold XDF1663_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_1 : Q.Le XDF1663_1 (LwS gDF1663 (UDF1663.drop 251) (LDF1663.drop 251) (ADF1663.drop 251) 251 250 XDF1663_0) := by
  unfold XDF1663_1 XDF1663_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_2 : Q.Le XDF1663_2 (LwS gDF1663 (UDF1663.drop 501) (LDF1663.drop 501) (ADF1663.drop 501) 501 250 XDF1663_1) := by
  unfold XDF1663_2 XDF1663_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_3 : Q.Le XDF1663_3 (LwS gDF1663 (UDF1663.drop 751) (LDF1663.drop 751) (ADF1663.drop 751) 751 250 XDF1663_2) := by
  unfold XDF1663_3 XDF1663_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_4 : Q.Le XDF1663_4 (LwS gDF1663 (UDF1663.drop 1001) (LDF1663.drop 1001) (ADF1663.drop 1001) 1001 250 XDF1663_3) := by
  unfold XDF1663_4 XDF1663_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_5 : Q.Le XDF1663_5 (LwS gDF1663 (UDF1663.drop 1251) (LDF1663.drop 1251) (ADF1663.drop 1251) 1251 250 XDF1663_4) := by
  unfold XDF1663_5 XDF1663_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_6 : Q.Le XDF1663_6 (LwS gDF1663 (UDF1663.drop 1501) (LDF1663.drop 1501) (ADF1663.drop 1501) 1501 250 XDF1663_5) := by
  unfold XDF1663_6 XDF1663_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_7 : Q.Le XDF1663_7 (LwS gDF1663 (UDF1663.drop 1751) (LDF1663.drop 1751) (ADF1663.drop 1751) 1751 250 XDF1663_6) := by
  unfold XDF1663_7 XDF1663_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_8 : Q.Le XDF1663_8 (LwS gDF1663 (UDF1663.drop 2001) (LDF1663.drop 2001) (ADF1663.drop 2001) 2001 250 XDF1663_7) := by
  unfold XDF1663_8 XDF1663_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_9 : Q.Le XDF1663_9 (LwS gDF1663 (UDF1663.drop 2251) (LDF1663.drop 2251) (ADF1663.drop 2251) 2251 250 XDF1663_8) := by
  unfold XDF1663_9 XDF1663_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_10 : Q.Le XDF1663_10 (LwS gDF1663 (UDF1663.drop 2501) (LDF1663.drop 2501) (ADF1663.drop 2501) 2501 250 XDF1663_9) := by
  unfold XDF1663_10 XDF1663_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_11 : Q.Le XDF1663_11 (LwS gDF1663 (UDF1663.drop 2751) (LDF1663.drop 2751) (ADF1663.drop 2751) 2751 250 XDF1663_10) := by
  unfold XDF1663_11 XDF1663_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_12 : Q.Le XDF1663_12 (LwS gDF1663 (UDF1663.drop 3001) (LDF1663.drop 3001) (ADF1663.drop 3001) 3001 250 XDF1663_11) := by
  unfold XDF1663_12 XDF1663_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_13 : Q.Le XDF1663_13 (LwS gDF1663 (UDF1663.drop 3251) (LDF1663.drop 3251) (ADF1663.drop 3251) 3251 250 XDF1663_12) := by
  unfold XDF1663_13 XDF1663_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_14 : Q.Le XDF1663_14 (LwS gDF1663 (UDF1663.drop 3501) (LDF1663.drop 3501) (ADF1663.drop 3501) 3501 250 XDF1663_13) := by
  unfold XDF1663_14 XDF1663_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_15 : Q.Le XDF1663_15 (LwS gDF1663 (UDF1663.drop 3751) (LDF1663.drop 3751) (ADF1663.drop 3751) 3751 250 XDF1663_14) := by
  unfold XDF1663_15 XDF1663_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_16 : Q.Le XDF1663_16 (LwS gDF1663 (UDF1663.drop 4001) (LDF1663.drop 4001) (ADF1663.drop 4001) 4001 250 XDF1663_15) := by
  unfold XDF1663_16 XDF1663_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1663_17 : Q.Le XDF1663_17 (LwS gDF1663 (UDF1663.drop 4251) (LDF1663.drop 4251) (ADF1663.drop 4251) 4251 240 XDF1663_16) := by
  unfold XDF1663_17 XDF1663_16; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
