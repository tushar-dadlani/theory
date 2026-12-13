/-
  TDLean.Millennium.BSDCubeDerF1987c -- kernel checks `tLDF1987_18` … `lwFDF1987_30` of `BSDCubeDerF1987` (generated; see `BSDCubeDerF1987`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1987a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1987_18 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (7200 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000)) && decide (Q.Le 0 (pwQ e0DF1987 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_19 : ∀ i, i < 149 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (7600 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 149 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000)) && decide (Q.Le 0 (pwQ e0DF1987 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1987_0 : ∀ m, m < 2000 → TbOKF (4 * (-26650141 : ℤ) + 1) trDF1987 stDF1987 pdDF1987 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1987_1 : ∀ i, i < 2000 → TbOKF (4 * (-26650141 : ℤ) + 1) trDF1987 stDF1987 pdDF1987 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1987_2 : ∀ i, i < 2000 → TbOKF (4 * (-26650141 : ℤ) + 1) trDF1987 stDF1987 pdDF1987 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1987_3 : ∀ i, i < 1750 → TbOKF (4 * (-26650141 : ℤ) + 1) trDF1987 stDF1987 pdDF1987 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1987_0 : Q.Le XDF1987_0 (LwE gDF1987 UDF1987 LDF1987 ADF1987 250) := by unfold XDF1987_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_1 : Q.Le XDF1987_1 (LwS gDF1987 (UDF1987.drop 251) (LDF1987.drop 251) (ADF1987.drop 251) 251 250 XDF1987_0) := by
  unfold XDF1987_1 XDF1987_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_2 : Q.Le XDF1987_2 (LwS gDF1987 (UDF1987.drop 501) (LDF1987.drop 501) (ADF1987.drop 501) 501 250 XDF1987_1) := by
  unfold XDF1987_2 XDF1987_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_3 : Q.Le XDF1987_3 (LwS gDF1987 (UDF1987.drop 751) (LDF1987.drop 751) (ADF1987.drop 751) 751 250 XDF1987_2) := by
  unfold XDF1987_3 XDF1987_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_4 : Q.Le XDF1987_4 (LwS gDF1987 (UDF1987.drop 1001) (LDF1987.drop 1001) (ADF1987.drop 1001) 1001 250 XDF1987_3) := by
  unfold XDF1987_4 XDF1987_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_5 : Q.Le XDF1987_5 (LwS gDF1987 (UDF1987.drop 1251) (LDF1987.drop 1251) (ADF1987.drop 1251) 1251 250 XDF1987_4) := by
  unfold XDF1987_5 XDF1987_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_6 : Q.Le XDF1987_6 (LwS gDF1987 (UDF1987.drop 1501) (LDF1987.drop 1501) (ADF1987.drop 1501) 1501 250 XDF1987_5) := by
  unfold XDF1987_6 XDF1987_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_7 : Q.Le XDF1987_7 (LwS gDF1987 (UDF1987.drop 1751) (LDF1987.drop 1751) (ADF1987.drop 1751) 1751 250 XDF1987_6) := by
  unfold XDF1987_7 XDF1987_6; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_8 : Q.Le XDF1987_8 (LwS gDF1987 (UDF1987.drop 2001) (LDF1987.drop 2001) (ADF1987.drop 2001) 2001 250 XDF1987_7) := by
  unfold XDF1987_8 XDF1987_7; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_9 : Q.Le XDF1987_9 (LwS gDF1987 (UDF1987.drop 2251) (LDF1987.drop 2251) (ADF1987.drop 2251) 2251 250 XDF1987_8) := by
  unfold XDF1987_9 XDF1987_8; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_10 : Q.Le XDF1987_10 (LwS gDF1987 (UDF1987.drop 2501) (LDF1987.drop 2501) (ADF1987.drop 2501) 2501 250 XDF1987_9) := by
  unfold XDF1987_10 XDF1987_9; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_11 : Q.Le XDF1987_11 (LwS gDF1987 (UDF1987.drop 2751) (LDF1987.drop 2751) (ADF1987.drop 2751) 2751 250 XDF1987_10) := by
  unfold XDF1987_11 XDF1987_10; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_12 : Q.Le XDF1987_12 (LwS gDF1987 (UDF1987.drop 3001) (LDF1987.drop 3001) (ADF1987.drop 3001) 3001 250 XDF1987_11) := by
  unfold XDF1987_12 XDF1987_11; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_13 : Q.Le XDF1987_13 (LwS gDF1987 (UDF1987.drop 3251) (LDF1987.drop 3251) (ADF1987.drop 3251) 3251 250 XDF1987_12) := by
  unfold XDF1987_13 XDF1987_12; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_14 : Q.Le XDF1987_14 (LwS gDF1987 (UDF1987.drop 3501) (LDF1987.drop 3501) (ADF1987.drop 3501) 3501 250 XDF1987_13) := by
  unfold XDF1987_14 XDF1987_13; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_15 : Q.Le XDF1987_15 (LwS gDF1987 (UDF1987.drop 3751) (LDF1987.drop 3751) (ADF1987.drop 3751) 3751 250 XDF1987_14) := by
  unfold XDF1987_15 XDF1987_14; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_16 : Q.Le XDF1987_16 (LwS gDF1987 (UDF1987.drop 4001) (LDF1987.drop 4001) (ADF1987.drop 4001) 4001 250 XDF1987_15) := by
  unfold XDF1987_16 XDF1987_15; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_17 : Q.Le XDF1987_17 (LwS gDF1987 (UDF1987.drop 4251) (LDF1987.drop 4251) (ADF1987.drop 4251) 4251 250 XDF1987_16) := by
  unfold XDF1987_17 XDF1987_16; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_18 : Q.Le XDF1987_18 (LwS gDF1987 (UDF1987.drop 4501) (LDF1987.drop 4501) (ADF1987.drop 4501) 4501 250 XDF1987_17) := by
  unfold XDF1987_18 XDF1987_17; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_19 : Q.Le XDF1987_19 (LwS gDF1987 (UDF1987.drop 4751) (LDF1987.drop 4751) (ADF1987.drop 4751) 4751 250 XDF1987_18) := by
  unfold XDF1987_19 XDF1987_18; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_20 : Q.Le XDF1987_20 (LwS gDF1987 (UDF1987.drop 5001) (LDF1987.drop 5001) (ADF1987.drop 5001) 5001 250 XDF1987_19) := by
  unfold XDF1987_20 XDF1987_19; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_21 : Q.Le XDF1987_21 (LwS gDF1987 (UDF1987.drop 5251) (LDF1987.drop 5251) (ADF1987.drop 5251) 5251 250 XDF1987_20) := by
  unfold XDF1987_21 XDF1987_20; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_22 : Q.Le XDF1987_22 (LwS gDF1987 (UDF1987.drop 5501) (LDF1987.drop 5501) (ADF1987.drop 5501) 5501 250 XDF1987_21) := by
  unfold XDF1987_22 XDF1987_21; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_23 : Q.Le XDF1987_23 (LwS gDF1987 (UDF1987.drop 5751) (LDF1987.drop 5751) (ADF1987.drop 5751) 5751 250 XDF1987_22) := by
  unfold XDF1987_23 XDF1987_22; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_24 : Q.Le XDF1987_24 (LwS gDF1987 (UDF1987.drop 6001) (LDF1987.drop 6001) (ADF1987.drop 6001) 6001 250 XDF1987_23) := by
  unfold XDF1987_24 XDF1987_23; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_25 : Q.Le XDF1987_25 (LwS gDF1987 (UDF1987.drop 6251) (LDF1987.drop 6251) (ADF1987.drop 6251) 6251 250 XDF1987_24) := by
  unfold XDF1987_25 XDF1987_24; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_26 : Q.Le XDF1987_26 (LwS gDF1987 (UDF1987.drop 6501) (LDF1987.drop 6501) (ADF1987.drop 6501) 6501 250 XDF1987_25) := by
  unfold XDF1987_26 XDF1987_25; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_27 : Q.Le XDF1987_27 (LwS gDF1987 (UDF1987.drop 6751) (LDF1987.drop 6751) (ADF1987.drop 6751) 6751 250 XDF1987_26) := by
  unfold XDF1987_27 XDF1987_26; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_28 : Q.Le XDF1987_28 (LwS gDF1987 (UDF1987.drop 7001) (LDF1987.drop 7001) (ADF1987.drop 7001) 7001 250 XDF1987_27) := by
  unfold XDF1987_28 XDF1987_27; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_29 : Q.Le XDF1987_29 (LwS gDF1987 (UDF1987.drop 7251) (LDF1987.drop 7251) (ADF1987.drop 7251) 7251 250 XDF1987_28) := by
  unfold XDF1987_29 XDF1987_28; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1987_30 : Q.Le XDF1987_30 (LwS gDF1987 (UDF1987.drop 7501) (LDF1987.drop 7501) (ADF1987.drop 7501) 7501 249 XDF1987_29) := by
  unfold XDF1987_30 XDF1987_29; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
