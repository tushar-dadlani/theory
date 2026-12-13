/-
  TDLean.Millennium.BSDCubeDerF1583c -- kernel checks `tLDF1583_20` … `lwFDF1583_36` of `BSDCubeDerF1583` (generated; see `BSDCubeDerF1583`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1583a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1583_20 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (8000 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000)) && decide (Q.Le 0 (pwQ e0DF1583 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_21 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (8400 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000)) && decide (Q.Le 0 (pwQ e0DF1583 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_22 : ∀ i, i < 248 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (8800 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 248 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000)) && decide (Q.Le 0 (pwQ e0DF1583 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1583_0 : ∀ m, m < 2000 → TbOKF (4 * (-16914751 : ℤ) + 1) trDF1583 stDF1583 pdDF1583 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1583_1 : ∀ i, i < 2000 → TbOKF (4 * (-16914751 : ℤ) + 1) trDF1583 stDF1583 pdDF1583 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1583_2 : ∀ i, i < 2000 → TbOKF (4 * (-16914751 : ℤ) + 1) trDF1583 stDF1583 pdDF1583 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1583_3 : ∀ i, i < 2000 → TbOKF (4 * (-16914751 : ℤ) + 1) trDF1583 stDF1583 pdDF1583 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1583_4 : ∀ i, i < 1049 → TbOKF (4 * (-16914751 : ℤ) + 1) trDF1583 stDF1583 pdDF1583 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1583_0 : Q.Le XDF1583_0 (LwE gDF1583 UDF1583 LDF1583 ADF1583 250) := by unfold XDF1583_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_1 : Q.Le XDF1583_1 (LwS gDF1583 (UDF1583.drop 251) (LDF1583.drop 251) (ADF1583.drop 251) 251 250 XDF1583_0) := by
  unfold XDF1583_1 XDF1583_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_2 : Q.Le XDF1583_2 (LwS gDF1583 (UDF1583.drop 501) (LDF1583.drop 501) (ADF1583.drop 501) 501 250 XDF1583_1) := by
  unfold XDF1583_2 XDF1583_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_3 : Q.Le XDF1583_3 (LwS gDF1583 (UDF1583.drop 751) (LDF1583.drop 751) (ADF1583.drop 751) 751 250 XDF1583_2) := by
  unfold XDF1583_3 XDF1583_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_4 : Q.Le XDF1583_4 (LwS gDF1583 (UDF1583.drop 1001) (LDF1583.drop 1001) (ADF1583.drop 1001) 1001 250 XDF1583_3) := by
  unfold XDF1583_4 XDF1583_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_5 : Q.Le XDF1583_5 (LwS gDF1583 (UDF1583.drop 1251) (LDF1583.drop 1251) (ADF1583.drop 1251) 1251 250 XDF1583_4) := by
  unfold XDF1583_5 XDF1583_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_6 : Q.Le XDF1583_6 (LwS gDF1583 (UDF1583.drop 1501) (LDF1583.drop 1501) (ADF1583.drop 1501) 1501 250 XDF1583_5) := by
  unfold XDF1583_6 XDF1583_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_7 : Q.Le XDF1583_7 (LwS gDF1583 (UDF1583.drop 1751) (LDF1583.drop 1751) (ADF1583.drop 1751) 1751 250 XDF1583_6) := by
  unfold XDF1583_7 XDF1583_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_8 : Q.Le XDF1583_8 (LwS gDF1583 (UDF1583.drop 2001) (LDF1583.drop 2001) (ADF1583.drop 2001) 2001 250 XDF1583_7) := by
  unfold XDF1583_8 XDF1583_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_9 : Q.Le XDF1583_9 (LwS gDF1583 (UDF1583.drop 2251) (LDF1583.drop 2251) (ADF1583.drop 2251) 2251 250 XDF1583_8) := by
  unfold XDF1583_9 XDF1583_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_10 : Q.Le XDF1583_10 (LwS gDF1583 (UDF1583.drop 2501) (LDF1583.drop 2501) (ADF1583.drop 2501) 2501 250 XDF1583_9) := by
  unfold XDF1583_10 XDF1583_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_11 : Q.Le XDF1583_11 (LwS gDF1583 (UDF1583.drop 2751) (LDF1583.drop 2751) (ADF1583.drop 2751) 2751 250 XDF1583_10) := by
  unfold XDF1583_11 XDF1583_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_12 : Q.Le XDF1583_12 (LwS gDF1583 (UDF1583.drop 3001) (LDF1583.drop 3001) (ADF1583.drop 3001) 3001 250 XDF1583_11) := by
  unfold XDF1583_12 XDF1583_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_13 : Q.Le XDF1583_13 (LwS gDF1583 (UDF1583.drop 3251) (LDF1583.drop 3251) (ADF1583.drop 3251) 3251 250 XDF1583_12) := by
  unfold XDF1583_13 XDF1583_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_14 : Q.Le XDF1583_14 (LwS gDF1583 (UDF1583.drop 3501) (LDF1583.drop 3501) (ADF1583.drop 3501) 3501 250 XDF1583_13) := by
  unfold XDF1583_14 XDF1583_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_15 : Q.Le XDF1583_15 (LwS gDF1583 (UDF1583.drop 3751) (LDF1583.drop 3751) (ADF1583.drop 3751) 3751 250 XDF1583_14) := by
  unfold XDF1583_15 XDF1583_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_16 : Q.Le XDF1583_16 (LwS gDF1583 (UDF1583.drop 4001) (LDF1583.drop 4001) (ADF1583.drop 4001) 4001 250 XDF1583_15) := by
  unfold XDF1583_16 XDF1583_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_17 : Q.Le XDF1583_17 (LwS gDF1583 (UDF1583.drop 4251) (LDF1583.drop 4251) (ADF1583.drop 4251) 4251 250 XDF1583_16) := by
  unfold XDF1583_17 XDF1583_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_18 : Q.Le XDF1583_18 (LwS gDF1583 (UDF1583.drop 4501) (LDF1583.drop 4501) (ADF1583.drop 4501) 4501 250 XDF1583_17) := by
  unfold XDF1583_18 XDF1583_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_19 : Q.Le XDF1583_19 (LwS gDF1583 (UDF1583.drop 4751) (LDF1583.drop 4751) (ADF1583.drop 4751) 4751 250 XDF1583_18) := by
  unfold XDF1583_19 XDF1583_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_20 : Q.Le XDF1583_20 (LwS gDF1583 (UDF1583.drop 5001) (LDF1583.drop 5001) (ADF1583.drop 5001) 5001 250 XDF1583_19) := by
  unfold XDF1583_20 XDF1583_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_21 : Q.Le XDF1583_21 (LwS gDF1583 (UDF1583.drop 5251) (LDF1583.drop 5251) (ADF1583.drop 5251) 5251 250 XDF1583_20) := by
  unfold XDF1583_21 XDF1583_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_22 : Q.Le XDF1583_22 (LwS gDF1583 (UDF1583.drop 5501) (LDF1583.drop 5501) (ADF1583.drop 5501) 5501 250 XDF1583_21) := by
  unfold XDF1583_22 XDF1583_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_23 : Q.Le XDF1583_23 (LwS gDF1583 (UDF1583.drop 5751) (LDF1583.drop 5751) (ADF1583.drop 5751) 5751 250 XDF1583_22) := by
  unfold XDF1583_23 XDF1583_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_24 : Q.Le XDF1583_24 (LwS gDF1583 (UDF1583.drop 6001) (LDF1583.drop 6001) (ADF1583.drop 6001) 6001 250 XDF1583_23) := by
  unfold XDF1583_24 XDF1583_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_25 : Q.Le XDF1583_25 (LwS gDF1583 (UDF1583.drop 6251) (LDF1583.drop 6251) (ADF1583.drop 6251) 6251 250 XDF1583_24) := by
  unfold XDF1583_25 XDF1583_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_26 : Q.Le XDF1583_26 (LwS gDF1583 (UDF1583.drop 6501) (LDF1583.drop 6501) (ADF1583.drop 6501) 6501 250 XDF1583_25) := by
  unfold XDF1583_26 XDF1583_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_27 : Q.Le XDF1583_27 (LwS gDF1583 (UDF1583.drop 6751) (LDF1583.drop 6751) (ADF1583.drop 6751) 6751 250 XDF1583_26) := by
  unfold XDF1583_27 XDF1583_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_28 : Q.Le XDF1583_28 (LwS gDF1583 (UDF1583.drop 7001) (LDF1583.drop 7001) (ADF1583.drop 7001) 7001 250 XDF1583_27) := by
  unfold XDF1583_28 XDF1583_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_29 : Q.Le XDF1583_29 (LwS gDF1583 (UDF1583.drop 7251) (LDF1583.drop 7251) (ADF1583.drop 7251) 7251 250 XDF1583_28) := by
  unfold XDF1583_29 XDF1583_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_30 : Q.Le XDF1583_30 (LwS gDF1583 (UDF1583.drop 7501) (LDF1583.drop 7501) (ADF1583.drop 7501) 7501 250 XDF1583_29) := by
  unfold XDF1583_30 XDF1583_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_31 : Q.Le XDF1583_31 (LwS gDF1583 (UDF1583.drop 7751) (LDF1583.drop 7751) (ADF1583.drop 7751) 7751 250 XDF1583_30) := by
  unfold XDF1583_31 XDF1583_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_32 : Q.Le XDF1583_32 (LwS gDF1583 (UDF1583.drop 8001) (LDF1583.drop 8001) (ADF1583.drop 8001) 8001 250 XDF1583_31) := by
  unfold XDF1583_32 XDF1583_31; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_33 : Q.Le XDF1583_33 (LwS gDF1583 (UDF1583.drop 8251) (LDF1583.drop 8251) (ADF1583.drop 8251) 8251 250 XDF1583_32) := by
  unfold XDF1583_33 XDF1583_32; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_34 : Q.Le XDF1583_34 (LwS gDF1583 (UDF1583.drop 8501) (LDF1583.drop 8501) (ADF1583.drop 8501) 8501 250 XDF1583_33) := by
  unfold XDF1583_34 XDF1583_33; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_35 : Q.Le XDF1583_35 (LwS gDF1583 (UDF1583.drop 8751) (LDF1583.drop 8751) (ADF1583.drop 8751) 8751 250 XDF1583_34) := by
  unfold XDF1583_35 XDF1583_34; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1583_36 : Q.Le XDF1583_36 (LwS gDF1583 (UDF1583.drop 9001) (LDF1583.drop 9001) (ADF1583.drop 9001) 9001 48 XDF1583_35) := by
  unfold XDF1583_36 XDF1583_35; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
