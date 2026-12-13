/-
  TDLean.Millennium.BSDCubeDerF1601c -- kernel checks `tLDF1601_19` … `lwFDF1601_33` of `BSDCubeDerF1601` (generated; see `BSDCubeDerF1601`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1601a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1601_19 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (7600 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_20 : ∀ i, i < 319 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (8000 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 319 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 8000)) && decide (Q.Le 0 (pwQ e0DF1601 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1601_0 : ∀ m, m < 2000 → TbOKF (4 * (-17301607 : ℤ) + 1) trDF1601 stDF1601 pdDF1601 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1601_1 : ∀ i, i < 2000 → TbOKF (4 * (-17301607 : ℤ) + 1) trDF1601 stDF1601 pdDF1601 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1601_2 : ∀ i, i < 2000 → TbOKF (4 * (-17301607 : ℤ) + 1) trDF1601 stDF1601 pdDF1601 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1601_3 : ∀ i, i < 2000 → TbOKF (4 * (-17301607 : ℤ) + 1) trDF1601 stDF1601 pdDF1601 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1601_4 : ∀ i, i < 320 → TbOKF (4 * (-17301607 : ℤ) + 1) trDF1601 stDF1601 pdDF1601 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1601_0 : Q.Le XDF1601_0 (LwE gDF1601 UDF1601 LDF1601 ADF1601 250) := by unfold XDF1601_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_1 : Q.Le XDF1601_1 (LwS gDF1601 (UDF1601.drop 251) (LDF1601.drop 251) (ADF1601.drop 251) 251 250 XDF1601_0) := by
  unfold XDF1601_1 XDF1601_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_2 : Q.Le XDF1601_2 (LwS gDF1601 (UDF1601.drop 501) (LDF1601.drop 501) (ADF1601.drop 501) 501 250 XDF1601_1) := by
  unfold XDF1601_2 XDF1601_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_3 : Q.Le XDF1601_3 (LwS gDF1601 (UDF1601.drop 751) (LDF1601.drop 751) (ADF1601.drop 751) 751 250 XDF1601_2) := by
  unfold XDF1601_3 XDF1601_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_4 : Q.Le XDF1601_4 (LwS gDF1601 (UDF1601.drop 1001) (LDF1601.drop 1001) (ADF1601.drop 1001) 1001 250 XDF1601_3) := by
  unfold XDF1601_4 XDF1601_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_5 : Q.Le XDF1601_5 (LwS gDF1601 (UDF1601.drop 1251) (LDF1601.drop 1251) (ADF1601.drop 1251) 1251 250 XDF1601_4) := by
  unfold XDF1601_5 XDF1601_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_6 : Q.Le XDF1601_6 (LwS gDF1601 (UDF1601.drop 1501) (LDF1601.drop 1501) (ADF1601.drop 1501) 1501 250 XDF1601_5) := by
  unfold XDF1601_6 XDF1601_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_7 : Q.Le XDF1601_7 (LwS gDF1601 (UDF1601.drop 1751) (LDF1601.drop 1751) (ADF1601.drop 1751) 1751 250 XDF1601_6) := by
  unfold XDF1601_7 XDF1601_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_8 : Q.Le XDF1601_8 (LwS gDF1601 (UDF1601.drop 2001) (LDF1601.drop 2001) (ADF1601.drop 2001) 2001 250 XDF1601_7) := by
  unfold XDF1601_8 XDF1601_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_9 : Q.Le XDF1601_9 (LwS gDF1601 (UDF1601.drop 2251) (LDF1601.drop 2251) (ADF1601.drop 2251) 2251 250 XDF1601_8) := by
  unfold XDF1601_9 XDF1601_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_10 : Q.Le XDF1601_10 (LwS gDF1601 (UDF1601.drop 2501) (LDF1601.drop 2501) (ADF1601.drop 2501) 2501 250 XDF1601_9) := by
  unfold XDF1601_10 XDF1601_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_11 : Q.Le XDF1601_11 (LwS gDF1601 (UDF1601.drop 2751) (LDF1601.drop 2751) (ADF1601.drop 2751) 2751 250 XDF1601_10) := by
  unfold XDF1601_11 XDF1601_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_12 : Q.Le XDF1601_12 (LwS gDF1601 (UDF1601.drop 3001) (LDF1601.drop 3001) (ADF1601.drop 3001) 3001 250 XDF1601_11) := by
  unfold XDF1601_12 XDF1601_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_13 : Q.Le XDF1601_13 (LwS gDF1601 (UDF1601.drop 3251) (LDF1601.drop 3251) (ADF1601.drop 3251) 3251 250 XDF1601_12) := by
  unfold XDF1601_13 XDF1601_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_14 : Q.Le XDF1601_14 (LwS gDF1601 (UDF1601.drop 3501) (LDF1601.drop 3501) (ADF1601.drop 3501) 3501 250 XDF1601_13) := by
  unfold XDF1601_14 XDF1601_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_15 : Q.Le XDF1601_15 (LwS gDF1601 (UDF1601.drop 3751) (LDF1601.drop 3751) (ADF1601.drop 3751) 3751 250 XDF1601_14) := by
  unfold XDF1601_15 XDF1601_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_16 : Q.Le XDF1601_16 (LwS gDF1601 (UDF1601.drop 4001) (LDF1601.drop 4001) (ADF1601.drop 4001) 4001 250 XDF1601_15) := by
  unfold XDF1601_16 XDF1601_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_17 : Q.Le XDF1601_17 (LwS gDF1601 (UDF1601.drop 4251) (LDF1601.drop 4251) (ADF1601.drop 4251) 4251 250 XDF1601_16) := by
  unfold XDF1601_17 XDF1601_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_18 : Q.Le XDF1601_18 (LwS gDF1601 (UDF1601.drop 4501) (LDF1601.drop 4501) (ADF1601.drop 4501) 4501 250 XDF1601_17) := by
  unfold XDF1601_18 XDF1601_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_19 : Q.Le XDF1601_19 (LwS gDF1601 (UDF1601.drop 4751) (LDF1601.drop 4751) (ADF1601.drop 4751) 4751 250 XDF1601_18) := by
  unfold XDF1601_19 XDF1601_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_20 : Q.Le XDF1601_20 (LwS gDF1601 (UDF1601.drop 5001) (LDF1601.drop 5001) (ADF1601.drop 5001) 5001 250 XDF1601_19) := by
  unfold XDF1601_20 XDF1601_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_21 : Q.Le XDF1601_21 (LwS gDF1601 (UDF1601.drop 5251) (LDF1601.drop 5251) (ADF1601.drop 5251) 5251 250 XDF1601_20) := by
  unfold XDF1601_21 XDF1601_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_22 : Q.Le XDF1601_22 (LwS gDF1601 (UDF1601.drop 5501) (LDF1601.drop 5501) (ADF1601.drop 5501) 5501 250 XDF1601_21) := by
  unfold XDF1601_22 XDF1601_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_23 : Q.Le XDF1601_23 (LwS gDF1601 (UDF1601.drop 5751) (LDF1601.drop 5751) (ADF1601.drop 5751) 5751 250 XDF1601_22) := by
  unfold XDF1601_23 XDF1601_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_24 : Q.Le XDF1601_24 (LwS gDF1601 (UDF1601.drop 6001) (LDF1601.drop 6001) (ADF1601.drop 6001) 6001 250 XDF1601_23) := by
  unfold XDF1601_24 XDF1601_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_25 : Q.Le XDF1601_25 (LwS gDF1601 (UDF1601.drop 6251) (LDF1601.drop 6251) (ADF1601.drop 6251) 6251 250 XDF1601_24) := by
  unfold XDF1601_25 XDF1601_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_26 : Q.Le XDF1601_26 (LwS gDF1601 (UDF1601.drop 6501) (LDF1601.drop 6501) (ADF1601.drop 6501) 6501 250 XDF1601_25) := by
  unfold XDF1601_26 XDF1601_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_27 : Q.Le XDF1601_27 (LwS gDF1601 (UDF1601.drop 6751) (LDF1601.drop 6751) (ADF1601.drop 6751) 6751 250 XDF1601_26) := by
  unfold XDF1601_27 XDF1601_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_28 : Q.Le XDF1601_28 (LwS gDF1601 (UDF1601.drop 7001) (LDF1601.drop 7001) (ADF1601.drop 7001) 7001 250 XDF1601_27) := by
  unfold XDF1601_28 XDF1601_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_29 : Q.Le XDF1601_29 (LwS gDF1601 (UDF1601.drop 7251) (LDF1601.drop 7251) (ADF1601.drop 7251) 7251 250 XDF1601_28) := by
  unfold XDF1601_29 XDF1601_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_30 : Q.Le XDF1601_30 (LwS gDF1601 (UDF1601.drop 7501) (LDF1601.drop 7501) (ADF1601.drop 7501) 7501 250 XDF1601_29) := by
  unfold XDF1601_30 XDF1601_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_31 : Q.Le XDF1601_31 (LwS gDF1601 (UDF1601.drop 7751) (LDF1601.drop 7751) (ADF1601.drop 7751) 7751 250 XDF1601_30) := by
  unfold XDF1601_31 XDF1601_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_32 : Q.Le XDF1601_32 (LwS gDF1601 (UDF1601.drop 8001) (LDF1601.drop 8001) (ADF1601.drop 8001) 8001 250 XDF1601_31) := by
  unfold XDF1601_32 XDF1601_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1601_33 : Q.Le XDF1601_33 (LwS gDF1601 (UDF1601.drop 8251) (LDF1601.drop 8251) (ADF1601.drop 8251) 8251 69 XDF1601_32) := by
  unfold XDF1601_33 XDF1601_32; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
