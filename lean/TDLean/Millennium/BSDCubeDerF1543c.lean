/-
  TDLean.Millennium.BSDCubeDerF1543c -- kernel checks `tLDF1543_18` … `lwFDF1543_32` of `BSDCubeDerF1543` (generated; see `BSDCubeDerF1543`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1543a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1543_18 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (7200 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_19 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (7600 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_20 : ∀ i, i < 17 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (8000 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 17 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 8000)) && decide (Q.Le 0 (pwQ e0DF1543 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1543_0 : ∀ m, m < 2000 → TbOKF (4 * (-16070731 : ℤ) + 1) trDF1543 stDF1543 pdDF1543 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1543_1 : ∀ i, i < 2000 → TbOKF (4 * (-16070731 : ℤ) + 1) trDF1543 stDF1543 pdDF1543 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1543_2 : ∀ i, i < 2000 → TbOKF (4 * (-16070731 : ℤ) + 1) trDF1543 stDF1543 pdDF1543 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1543_3 : ∀ i, i < 2000 → TbOKF (4 * (-16070731 : ℤ) + 1) trDF1543 stDF1543 pdDF1543 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1543_4 : ∀ i, i < 18 → TbOKF (4 * (-16070731 : ℤ) + 1) trDF1543 stDF1543 pdDF1543 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1543_0 : Q.Le XDF1543_0 (LwE gDF1543 UDF1543 LDF1543 ADF1543 250) := by unfold XDF1543_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_1 : Q.Le XDF1543_1 (LwS gDF1543 (UDF1543.drop 251) (LDF1543.drop 251) (ADF1543.drop 251) 251 250 XDF1543_0) := by
  unfold XDF1543_1 XDF1543_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_2 : Q.Le XDF1543_2 (LwS gDF1543 (UDF1543.drop 501) (LDF1543.drop 501) (ADF1543.drop 501) 501 250 XDF1543_1) := by
  unfold XDF1543_2 XDF1543_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_3 : Q.Le XDF1543_3 (LwS gDF1543 (UDF1543.drop 751) (LDF1543.drop 751) (ADF1543.drop 751) 751 250 XDF1543_2) := by
  unfold XDF1543_3 XDF1543_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_4 : Q.Le XDF1543_4 (LwS gDF1543 (UDF1543.drop 1001) (LDF1543.drop 1001) (ADF1543.drop 1001) 1001 250 XDF1543_3) := by
  unfold XDF1543_4 XDF1543_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_5 : Q.Le XDF1543_5 (LwS gDF1543 (UDF1543.drop 1251) (LDF1543.drop 1251) (ADF1543.drop 1251) 1251 250 XDF1543_4) := by
  unfold XDF1543_5 XDF1543_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_6 : Q.Le XDF1543_6 (LwS gDF1543 (UDF1543.drop 1501) (LDF1543.drop 1501) (ADF1543.drop 1501) 1501 250 XDF1543_5) := by
  unfold XDF1543_6 XDF1543_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_7 : Q.Le XDF1543_7 (LwS gDF1543 (UDF1543.drop 1751) (LDF1543.drop 1751) (ADF1543.drop 1751) 1751 250 XDF1543_6) := by
  unfold XDF1543_7 XDF1543_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_8 : Q.Le XDF1543_8 (LwS gDF1543 (UDF1543.drop 2001) (LDF1543.drop 2001) (ADF1543.drop 2001) 2001 250 XDF1543_7) := by
  unfold XDF1543_8 XDF1543_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_9 : Q.Le XDF1543_9 (LwS gDF1543 (UDF1543.drop 2251) (LDF1543.drop 2251) (ADF1543.drop 2251) 2251 250 XDF1543_8) := by
  unfold XDF1543_9 XDF1543_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_10 : Q.Le XDF1543_10 (LwS gDF1543 (UDF1543.drop 2501) (LDF1543.drop 2501) (ADF1543.drop 2501) 2501 250 XDF1543_9) := by
  unfold XDF1543_10 XDF1543_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_11 : Q.Le XDF1543_11 (LwS gDF1543 (UDF1543.drop 2751) (LDF1543.drop 2751) (ADF1543.drop 2751) 2751 250 XDF1543_10) := by
  unfold XDF1543_11 XDF1543_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_12 : Q.Le XDF1543_12 (LwS gDF1543 (UDF1543.drop 3001) (LDF1543.drop 3001) (ADF1543.drop 3001) 3001 250 XDF1543_11) := by
  unfold XDF1543_12 XDF1543_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_13 : Q.Le XDF1543_13 (LwS gDF1543 (UDF1543.drop 3251) (LDF1543.drop 3251) (ADF1543.drop 3251) 3251 250 XDF1543_12) := by
  unfold XDF1543_13 XDF1543_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_14 : Q.Le XDF1543_14 (LwS gDF1543 (UDF1543.drop 3501) (LDF1543.drop 3501) (ADF1543.drop 3501) 3501 250 XDF1543_13) := by
  unfold XDF1543_14 XDF1543_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_15 : Q.Le XDF1543_15 (LwS gDF1543 (UDF1543.drop 3751) (LDF1543.drop 3751) (ADF1543.drop 3751) 3751 250 XDF1543_14) := by
  unfold XDF1543_15 XDF1543_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_16 : Q.Le XDF1543_16 (LwS gDF1543 (UDF1543.drop 4001) (LDF1543.drop 4001) (ADF1543.drop 4001) 4001 250 XDF1543_15) := by
  unfold XDF1543_16 XDF1543_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_17 : Q.Le XDF1543_17 (LwS gDF1543 (UDF1543.drop 4251) (LDF1543.drop 4251) (ADF1543.drop 4251) 4251 250 XDF1543_16) := by
  unfold XDF1543_17 XDF1543_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_18 : Q.Le XDF1543_18 (LwS gDF1543 (UDF1543.drop 4501) (LDF1543.drop 4501) (ADF1543.drop 4501) 4501 250 XDF1543_17) := by
  unfold XDF1543_18 XDF1543_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_19 : Q.Le XDF1543_19 (LwS gDF1543 (UDF1543.drop 4751) (LDF1543.drop 4751) (ADF1543.drop 4751) 4751 250 XDF1543_18) := by
  unfold XDF1543_19 XDF1543_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_20 : Q.Le XDF1543_20 (LwS gDF1543 (UDF1543.drop 5001) (LDF1543.drop 5001) (ADF1543.drop 5001) 5001 250 XDF1543_19) := by
  unfold XDF1543_20 XDF1543_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_21 : Q.Le XDF1543_21 (LwS gDF1543 (UDF1543.drop 5251) (LDF1543.drop 5251) (ADF1543.drop 5251) 5251 250 XDF1543_20) := by
  unfold XDF1543_21 XDF1543_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_22 : Q.Le XDF1543_22 (LwS gDF1543 (UDF1543.drop 5501) (LDF1543.drop 5501) (ADF1543.drop 5501) 5501 250 XDF1543_21) := by
  unfold XDF1543_22 XDF1543_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_23 : Q.Le XDF1543_23 (LwS gDF1543 (UDF1543.drop 5751) (LDF1543.drop 5751) (ADF1543.drop 5751) 5751 250 XDF1543_22) := by
  unfold XDF1543_23 XDF1543_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_24 : Q.Le XDF1543_24 (LwS gDF1543 (UDF1543.drop 6001) (LDF1543.drop 6001) (ADF1543.drop 6001) 6001 250 XDF1543_23) := by
  unfold XDF1543_24 XDF1543_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_25 : Q.Le XDF1543_25 (LwS gDF1543 (UDF1543.drop 6251) (LDF1543.drop 6251) (ADF1543.drop 6251) 6251 250 XDF1543_24) := by
  unfold XDF1543_25 XDF1543_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_26 : Q.Le XDF1543_26 (LwS gDF1543 (UDF1543.drop 6501) (LDF1543.drop 6501) (ADF1543.drop 6501) 6501 250 XDF1543_25) := by
  unfold XDF1543_26 XDF1543_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_27 : Q.Le XDF1543_27 (LwS gDF1543 (UDF1543.drop 6751) (LDF1543.drop 6751) (ADF1543.drop 6751) 6751 250 XDF1543_26) := by
  unfold XDF1543_27 XDF1543_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_28 : Q.Le XDF1543_28 (LwS gDF1543 (UDF1543.drop 7001) (LDF1543.drop 7001) (ADF1543.drop 7001) 7001 250 XDF1543_27) := by
  unfold XDF1543_28 XDF1543_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_29 : Q.Le XDF1543_29 (LwS gDF1543 (UDF1543.drop 7251) (LDF1543.drop 7251) (ADF1543.drop 7251) 7251 250 XDF1543_28) := by
  unfold XDF1543_29 XDF1543_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_30 : Q.Le XDF1543_30 (LwS gDF1543 (UDF1543.drop 7501) (LDF1543.drop 7501) (ADF1543.drop 7501) 7501 250 XDF1543_29) := by
  unfold XDF1543_30 XDF1543_29; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_31 : Q.Le XDF1543_31 (LwS gDF1543 (UDF1543.drop 7751) (LDF1543.drop 7751) (ADF1543.drop 7751) 7751 250 XDF1543_30) := by
  unfold XDF1543_31 XDF1543_30; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1543_32 : Q.Le XDF1543_32 (LwS gDF1543 (UDF1543.drop 8001) (LDF1543.drop 8001) (ADF1543.drop 8001) 8001 17 XDF1543_31) := by
  unfold XDF1543_32 XDF1543_31; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
