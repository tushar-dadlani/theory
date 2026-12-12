/-
  TDLean.Millennium.BSDCubeDerF1291b -- kernel checks `tUDF1291_0` … `lwFDF1291_7` of `BSDCubeDerF1291` (generated; see `BSDCubeDerF1291`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1291a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1291_0 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (0 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1291_1 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (400 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1291_2 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (800 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1291_3 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (1200 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1291_4 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (1600 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1291_5 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (2000 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_6 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (2400 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_7 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (2800 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_8 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (3200 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_9 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (3600 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_10 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (4000 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_11 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (4400 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_12 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (4800 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_13 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (5200 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_14 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (5600 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_15 : ∀ i, i < 400 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (6000 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1291_16 : ∀ i, i < 308 → PU gDF1291 (rr 99906422 93577) 1000000 UDF1291 (6400 + i) :=
  chkU_ok gDF1291 (rr 99906422 93577) 1000000 UDF1291 308 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_0 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (0 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1291_1 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (400 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1291_2 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (800 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1291_3 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (1200 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1291_4 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (1600 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1291_5 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (2000 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_6 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (2400 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_7 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (2800 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_8 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (3200 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_9 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (3600 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_10 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (4000 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_11 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (4400 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_12 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (4800 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_13 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (5200 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_14 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (5600 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_15 : ∀ i, i < 400 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (6000 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 6000)) && decide (Q.Le 0 (pwQ e0DF1291 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1291_16 : ∀ i, i < 308 → PL gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 (6400 + i) :=
  chkL_ok gDF1291 (rr 99906422 93577) e0DF1291 1000000 LDF1291 308 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99906422 93577) 2000)) && decide (Q.Le 0 (pwQ e0DF1291 2000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 4000)) && decide (Q.Le 0 (pwQ e0DF1291 4000)) && decide (Q.Le 0 (pwQ (rr 99906422 93577) 6000)) && decide (Q.Le 0 (pwQ e0DF1291 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1291_0 : ∀ m, m < 2000 → TbOKF (4 * (-11250097 : ℤ) + 1) trDF1291 stDF1291 pdDF1291 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1291_1 : ∀ i, i < 2000 → TbOKF (4 * (-11250097 : ℤ) + 1) trDF1291 stDF1291 pdDF1291 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1291_2 : ∀ i, i < 2000 → TbOKF (4 * (-11250097 : ℤ) + 1) trDF1291 stDF1291 pdDF1291 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1291_3 : ∀ i, i < 709 → TbOKF (4 * (-11250097 : ℤ) + 1) trDF1291 stDF1291 pdDF1291 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1291_0 : Q.Le XDF1291_0 (LwE gDF1291 UDF1291 LDF1291 ADF1291 250) := by unfold XDF1291_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_1 : Q.Le XDF1291_1 (LwS gDF1291 (UDF1291.drop 251) (LDF1291.drop 251) (ADF1291.drop 251) 251 250 XDF1291_0) := by
  unfold XDF1291_1 XDF1291_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_2 : Q.Le XDF1291_2 (LwS gDF1291 (UDF1291.drop 501) (LDF1291.drop 501) (ADF1291.drop 501) 501 250 XDF1291_1) := by
  unfold XDF1291_2 XDF1291_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_3 : Q.Le XDF1291_3 (LwS gDF1291 (UDF1291.drop 751) (LDF1291.drop 751) (ADF1291.drop 751) 751 250 XDF1291_2) := by
  unfold XDF1291_3 XDF1291_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_4 : Q.Le XDF1291_4 (LwS gDF1291 (UDF1291.drop 1001) (LDF1291.drop 1001) (ADF1291.drop 1001) 1001 250 XDF1291_3) := by
  unfold XDF1291_4 XDF1291_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_5 : Q.Le XDF1291_5 (LwS gDF1291 (UDF1291.drop 1251) (LDF1291.drop 1251) (ADF1291.drop 1251) 1251 250 XDF1291_4) := by
  unfold XDF1291_5 XDF1291_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_6 : Q.Le XDF1291_6 (LwS gDF1291 (UDF1291.drop 1501) (LDF1291.drop 1501) (ADF1291.drop 1501) 1501 250 XDF1291_5) := by
  unfold XDF1291_6 XDF1291_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1291_7 : Q.Le XDF1291_7 (LwS gDF1291 (UDF1291.drop 1751) (LDF1291.drop 1751) (ADF1291.drop 1751) 1751 250 XDF1291_6) := by
  unfold XDF1291_7 XDF1291_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
