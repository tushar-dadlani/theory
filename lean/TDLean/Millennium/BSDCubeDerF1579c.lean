/-
  TDLean.Millennium.BSDCubeDerF1579c -- kernel checks `tLDF1579_19` … `lwFDF1579_32` of `BSDCubeDerF1579` (generated; see `BSDCubeDerF1579`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1579a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1579_19 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (7600 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_20 : ∀ i, i < 204 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (8000 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 204 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 8000)) && decide (Q.Le 0 (pwQ e0DF1579 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1579_0 : ∀ m, m < 2000 → TbOKF (4 * (-16829377 : ℤ) + 1) trDF1579 stDF1579 pdDF1579 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1579_1 : ∀ i, i < 2000 → TbOKF (4 * (-16829377 : ℤ) + 1) trDF1579 stDF1579 pdDF1579 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1579_2 : ∀ i, i < 2000 → TbOKF (4 * (-16829377 : ℤ) + 1) trDF1579 stDF1579 pdDF1579 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1579_3 : ∀ i, i < 2000 → TbOKF (4 * (-16829377 : ℤ) + 1) trDF1579 stDF1579 pdDF1579 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1579_4 : ∀ i, i < 205 → TbOKF (4 * (-16829377 : ℤ) + 1) trDF1579 stDF1579 pdDF1579 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1579_0 : Q.Le XDF1579_0 (LwE gDF1579 UDF1579 LDF1579 ADF1579 250) := by unfold XDF1579_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_1 : Q.Le XDF1579_1 (LwS gDF1579 (UDF1579.drop 251) (LDF1579.drop 251) (ADF1579.drop 251) 251 250 XDF1579_0) := by
  unfold XDF1579_1 XDF1579_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_2 : Q.Le XDF1579_2 (LwS gDF1579 (UDF1579.drop 501) (LDF1579.drop 501) (ADF1579.drop 501) 501 250 XDF1579_1) := by
  unfold XDF1579_2 XDF1579_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_3 : Q.Le XDF1579_3 (LwS gDF1579 (UDF1579.drop 751) (LDF1579.drop 751) (ADF1579.drop 751) 751 250 XDF1579_2) := by
  unfold XDF1579_3 XDF1579_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_4 : Q.Le XDF1579_4 (LwS gDF1579 (UDF1579.drop 1001) (LDF1579.drop 1001) (ADF1579.drop 1001) 1001 250 XDF1579_3) := by
  unfold XDF1579_4 XDF1579_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_5 : Q.Le XDF1579_5 (LwS gDF1579 (UDF1579.drop 1251) (LDF1579.drop 1251) (ADF1579.drop 1251) 1251 250 XDF1579_4) := by
  unfold XDF1579_5 XDF1579_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_6 : Q.Le XDF1579_6 (LwS gDF1579 (UDF1579.drop 1501) (LDF1579.drop 1501) (ADF1579.drop 1501) 1501 250 XDF1579_5) := by
  unfold XDF1579_6 XDF1579_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_7 : Q.Le XDF1579_7 (LwS gDF1579 (UDF1579.drop 1751) (LDF1579.drop 1751) (ADF1579.drop 1751) 1751 250 XDF1579_6) := by
  unfold XDF1579_7 XDF1579_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_8 : Q.Le XDF1579_8 (LwS gDF1579 (UDF1579.drop 2001) (LDF1579.drop 2001) (ADF1579.drop 2001) 2001 250 XDF1579_7) := by
  unfold XDF1579_8 XDF1579_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_9 : Q.Le XDF1579_9 (LwS gDF1579 (UDF1579.drop 2251) (LDF1579.drop 2251) (ADF1579.drop 2251) 2251 250 XDF1579_8) := by
  unfold XDF1579_9 XDF1579_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_10 : Q.Le XDF1579_10 (LwS gDF1579 (UDF1579.drop 2501) (LDF1579.drop 2501) (ADF1579.drop 2501) 2501 250 XDF1579_9) := by
  unfold XDF1579_10 XDF1579_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_11 : Q.Le XDF1579_11 (LwS gDF1579 (UDF1579.drop 2751) (LDF1579.drop 2751) (ADF1579.drop 2751) 2751 250 XDF1579_10) := by
  unfold XDF1579_11 XDF1579_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_12 : Q.Le XDF1579_12 (LwS gDF1579 (UDF1579.drop 3001) (LDF1579.drop 3001) (ADF1579.drop 3001) 3001 250 XDF1579_11) := by
  unfold XDF1579_12 XDF1579_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_13 : Q.Le XDF1579_13 (LwS gDF1579 (UDF1579.drop 3251) (LDF1579.drop 3251) (ADF1579.drop 3251) 3251 250 XDF1579_12) := by
  unfold XDF1579_13 XDF1579_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_14 : Q.Le XDF1579_14 (LwS gDF1579 (UDF1579.drop 3501) (LDF1579.drop 3501) (ADF1579.drop 3501) 3501 250 XDF1579_13) := by
  unfold XDF1579_14 XDF1579_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_15 : Q.Le XDF1579_15 (LwS gDF1579 (UDF1579.drop 3751) (LDF1579.drop 3751) (ADF1579.drop 3751) 3751 250 XDF1579_14) := by
  unfold XDF1579_15 XDF1579_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_16 : Q.Le XDF1579_16 (LwS gDF1579 (UDF1579.drop 4001) (LDF1579.drop 4001) (ADF1579.drop 4001) 4001 250 XDF1579_15) := by
  unfold XDF1579_16 XDF1579_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_17 : Q.Le XDF1579_17 (LwS gDF1579 (UDF1579.drop 4251) (LDF1579.drop 4251) (ADF1579.drop 4251) 4251 250 XDF1579_16) := by
  unfold XDF1579_17 XDF1579_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_18 : Q.Le XDF1579_18 (LwS gDF1579 (UDF1579.drop 4501) (LDF1579.drop 4501) (ADF1579.drop 4501) 4501 250 XDF1579_17) := by
  unfold XDF1579_18 XDF1579_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_19 : Q.Le XDF1579_19 (LwS gDF1579 (UDF1579.drop 4751) (LDF1579.drop 4751) (ADF1579.drop 4751) 4751 250 XDF1579_18) := by
  unfold XDF1579_19 XDF1579_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_20 : Q.Le XDF1579_20 (LwS gDF1579 (UDF1579.drop 5001) (LDF1579.drop 5001) (ADF1579.drop 5001) 5001 250 XDF1579_19) := by
  unfold XDF1579_20 XDF1579_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_21 : Q.Le XDF1579_21 (LwS gDF1579 (UDF1579.drop 5251) (LDF1579.drop 5251) (ADF1579.drop 5251) 5251 250 XDF1579_20) := by
  unfold XDF1579_21 XDF1579_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_22 : Q.Le XDF1579_22 (LwS gDF1579 (UDF1579.drop 5501) (LDF1579.drop 5501) (ADF1579.drop 5501) 5501 250 XDF1579_21) := by
  unfold XDF1579_22 XDF1579_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_23 : Q.Le XDF1579_23 (LwS gDF1579 (UDF1579.drop 5751) (LDF1579.drop 5751) (ADF1579.drop 5751) 5751 250 XDF1579_22) := by
  unfold XDF1579_23 XDF1579_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_24 : Q.Le XDF1579_24 (LwS gDF1579 (UDF1579.drop 6001) (LDF1579.drop 6001) (ADF1579.drop 6001) 6001 250 XDF1579_23) := by
  unfold XDF1579_24 XDF1579_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_25 : Q.Le XDF1579_25 (LwS gDF1579 (UDF1579.drop 6251) (LDF1579.drop 6251) (ADF1579.drop 6251) 6251 250 XDF1579_24) := by
  unfold XDF1579_25 XDF1579_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_26 : Q.Le XDF1579_26 (LwS gDF1579 (UDF1579.drop 6501) (LDF1579.drop 6501) (ADF1579.drop 6501) 6501 250 XDF1579_25) := by
  unfold XDF1579_26 XDF1579_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_27 : Q.Le XDF1579_27 (LwS gDF1579 (UDF1579.drop 6751) (LDF1579.drop 6751) (ADF1579.drop 6751) 6751 250 XDF1579_26) := by
  unfold XDF1579_27 XDF1579_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_28 : Q.Le XDF1579_28 (LwS gDF1579 (UDF1579.drop 7001) (LDF1579.drop 7001) (ADF1579.drop 7001) 7001 250 XDF1579_27) := by
  unfold XDF1579_28 XDF1579_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_29 : Q.Le XDF1579_29 (LwS gDF1579 (UDF1579.drop 7251) (LDF1579.drop 7251) (ADF1579.drop 7251) 7251 250 XDF1579_28) := by
  unfold XDF1579_29 XDF1579_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_30 : Q.Le XDF1579_30 (LwS gDF1579 (UDF1579.drop 7501) (LDF1579.drop 7501) (ADF1579.drop 7501) 7501 250 XDF1579_29) := by
  unfold XDF1579_30 XDF1579_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_31 : Q.Le XDF1579_31 (LwS gDF1579 (UDF1579.drop 7751) (LDF1579.drop 7751) (ADF1579.drop 7751) 7751 250 XDF1579_30) := by
  unfold XDF1579_31 XDF1579_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1579_32 : Q.Le XDF1579_32 (LwS gDF1579 (UDF1579.drop 8001) (LDF1579.drop 8001) (ADF1579.drop 8001) 8001 204 XDF1579_31) := by
  unfold XDF1579_32 XDF1579_31; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
