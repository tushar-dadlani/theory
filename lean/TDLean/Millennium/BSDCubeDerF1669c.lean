/-
  TDLean.Millennium.BSDCubeDerF1669c -- kernel checks `tLDF1669_18` … `lwFDF1669_31` of `BSDCubeDerF1669` (generated; see `BSDCubeDerF1669`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1669a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1669_18 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (7200 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000)) && decide (Q.Le 0 (pwQ e0DF1669 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_19 : ∀ i, i < 205 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (7600 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 205 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000)) && decide (Q.Le 0 (pwQ e0DF1669 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1669_0 : ∀ m, m < 2000 → TbOKF (4 * (-18802537 : ℤ) + 1) trDF1669 stDF1669 pdDF1669 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1669_1 : ∀ i, i < 2000 → TbOKF (4 * (-18802537 : ℤ) + 1) trDF1669 stDF1669 pdDF1669 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1669_2 : ∀ i, i < 2000 → TbOKF (4 * (-18802537 : ℤ) + 1) trDF1669 stDF1669 pdDF1669 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1669_3 : ∀ i, i < 1806 → TbOKF (4 * (-18802537 : ℤ) + 1) trDF1669 stDF1669 pdDF1669 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1669_0 : Q.Le XDF1669_0 (LwE gDF1669 UDF1669 LDF1669 ADF1669 250) := by unfold XDF1669_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_1 : Q.Le XDF1669_1 (LwS gDF1669 (UDF1669.drop 251) (LDF1669.drop 251) (ADF1669.drop 251) 251 250 XDF1669_0) := by
  unfold XDF1669_1 XDF1669_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_2 : Q.Le XDF1669_2 (LwS gDF1669 (UDF1669.drop 501) (LDF1669.drop 501) (ADF1669.drop 501) 501 250 XDF1669_1) := by
  unfold XDF1669_2 XDF1669_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_3 : Q.Le XDF1669_3 (LwS gDF1669 (UDF1669.drop 751) (LDF1669.drop 751) (ADF1669.drop 751) 751 250 XDF1669_2) := by
  unfold XDF1669_3 XDF1669_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_4 : Q.Le XDF1669_4 (LwS gDF1669 (UDF1669.drop 1001) (LDF1669.drop 1001) (ADF1669.drop 1001) 1001 250 XDF1669_3) := by
  unfold XDF1669_4 XDF1669_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_5 : Q.Le XDF1669_5 (LwS gDF1669 (UDF1669.drop 1251) (LDF1669.drop 1251) (ADF1669.drop 1251) 1251 250 XDF1669_4) := by
  unfold XDF1669_5 XDF1669_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_6 : Q.Le XDF1669_6 (LwS gDF1669 (UDF1669.drop 1501) (LDF1669.drop 1501) (ADF1669.drop 1501) 1501 250 XDF1669_5) := by
  unfold XDF1669_6 XDF1669_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_7 : Q.Le XDF1669_7 (LwS gDF1669 (UDF1669.drop 1751) (LDF1669.drop 1751) (ADF1669.drop 1751) 1751 250 XDF1669_6) := by
  unfold XDF1669_7 XDF1669_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_8 : Q.Le XDF1669_8 (LwS gDF1669 (UDF1669.drop 2001) (LDF1669.drop 2001) (ADF1669.drop 2001) 2001 250 XDF1669_7) := by
  unfold XDF1669_8 XDF1669_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_9 : Q.Le XDF1669_9 (LwS gDF1669 (UDF1669.drop 2251) (LDF1669.drop 2251) (ADF1669.drop 2251) 2251 250 XDF1669_8) := by
  unfold XDF1669_9 XDF1669_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_10 : Q.Le XDF1669_10 (LwS gDF1669 (UDF1669.drop 2501) (LDF1669.drop 2501) (ADF1669.drop 2501) 2501 250 XDF1669_9) := by
  unfold XDF1669_10 XDF1669_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_11 : Q.Le XDF1669_11 (LwS gDF1669 (UDF1669.drop 2751) (LDF1669.drop 2751) (ADF1669.drop 2751) 2751 250 XDF1669_10) := by
  unfold XDF1669_11 XDF1669_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_12 : Q.Le XDF1669_12 (LwS gDF1669 (UDF1669.drop 3001) (LDF1669.drop 3001) (ADF1669.drop 3001) 3001 250 XDF1669_11) := by
  unfold XDF1669_12 XDF1669_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_13 : Q.Le XDF1669_13 (LwS gDF1669 (UDF1669.drop 3251) (LDF1669.drop 3251) (ADF1669.drop 3251) 3251 250 XDF1669_12) := by
  unfold XDF1669_13 XDF1669_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_14 : Q.Le XDF1669_14 (LwS gDF1669 (UDF1669.drop 3501) (LDF1669.drop 3501) (ADF1669.drop 3501) 3501 250 XDF1669_13) := by
  unfold XDF1669_14 XDF1669_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_15 : Q.Le XDF1669_15 (LwS gDF1669 (UDF1669.drop 3751) (LDF1669.drop 3751) (ADF1669.drop 3751) 3751 250 XDF1669_14) := by
  unfold XDF1669_15 XDF1669_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_16 : Q.Le XDF1669_16 (LwS gDF1669 (UDF1669.drop 4001) (LDF1669.drop 4001) (ADF1669.drop 4001) 4001 250 XDF1669_15) := by
  unfold XDF1669_16 XDF1669_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_17 : Q.Le XDF1669_17 (LwS gDF1669 (UDF1669.drop 4251) (LDF1669.drop 4251) (ADF1669.drop 4251) 4251 250 XDF1669_16) := by
  unfold XDF1669_17 XDF1669_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_18 : Q.Le XDF1669_18 (LwS gDF1669 (UDF1669.drop 4501) (LDF1669.drop 4501) (ADF1669.drop 4501) 4501 250 XDF1669_17) := by
  unfold XDF1669_18 XDF1669_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_19 : Q.Le XDF1669_19 (LwS gDF1669 (UDF1669.drop 4751) (LDF1669.drop 4751) (ADF1669.drop 4751) 4751 250 XDF1669_18) := by
  unfold XDF1669_19 XDF1669_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_20 : Q.Le XDF1669_20 (LwS gDF1669 (UDF1669.drop 5001) (LDF1669.drop 5001) (ADF1669.drop 5001) 5001 250 XDF1669_19) := by
  unfold XDF1669_20 XDF1669_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_21 : Q.Le XDF1669_21 (LwS gDF1669 (UDF1669.drop 5251) (LDF1669.drop 5251) (ADF1669.drop 5251) 5251 250 XDF1669_20) := by
  unfold XDF1669_21 XDF1669_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_22 : Q.Le XDF1669_22 (LwS gDF1669 (UDF1669.drop 5501) (LDF1669.drop 5501) (ADF1669.drop 5501) 5501 250 XDF1669_21) := by
  unfold XDF1669_22 XDF1669_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_23 : Q.Le XDF1669_23 (LwS gDF1669 (UDF1669.drop 5751) (LDF1669.drop 5751) (ADF1669.drop 5751) 5751 250 XDF1669_22) := by
  unfold XDF1669_23 XDF1669_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_24 : Q.Le XDF1669_24 (LwS gDF1669 (UDF1669.drop 6001) (LDF1669.drop 6001) (ADF1669.drop 6001) 6001 250 XDF1669_23) := by
  unfold XDF1669_24 XDF1669_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_25 : Q.Le XDF1669_25 (LwS gDF1669 (UDF1669.drop 6251) (LDF1669.drop 6251) (ADF1669.drop 6251) 6251 250 XDF1669_24) := by
  unfold XDF1669_25 XDF1669_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_26 : Q.Le XDF1669_26 (LwS gDF1669 (UDF1669.drop 6501) (LDF1669.drop 6501) (ADF1669.drop 6501) 6501 250 XDF1669_25) := by
  unfold XDF1669_26 XDF1669_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_27 : Q.Le XDF1669_27 (LwS gDF1669 (UDF1669.drop 6751) (LDF1669.drop 6751) (ADF1669.drop 6751) 6751 250 XDF1669_26) := by
  unfold XDF1669_27 XDF1669_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_28 : Q.Le XDF1669_28 (LwS gDF1669 (UDF1669.drop 7001) (LDF1669.drop 7001) (ADF1669.drop 7001) 7001 250 XDF1669_27) := by
  unfold XDF1669_28 XDF1669_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_29 : Q.Le XDF1669_29 (LwS gDF1669 (UDF1669.drop 7251) (LDF1669.drop 7251) (ADF1669.drop 7251) 7251 250 XDF1669_28) := by
  unfold XDF1669_29 XDF1669_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_30 : Q.Le XDF1669_30 (LwS gDF1669 (UDF1669.drop 7501) (LDF1669.drop 7501) (ADF1669.drop 7501) 7501 250 XDF1669_29) := by
  unfold XDF1669_30 XDF1669_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1669_31 : Q.Le XDF1669_31 (LwS gDF1669 (UDF1669.drop 7751) (LDF1669.drop 7751) (ADF1669.drop 7751) 7751 55 XDF1669_30) := by
  unfold XDF1669_31 XDF1669_30; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
