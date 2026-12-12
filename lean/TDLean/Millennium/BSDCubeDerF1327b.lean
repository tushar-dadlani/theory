/-
  TDLean.Millennium.BSDCubeDerF1327b -- kernel checks `tUDF1327_0` … `lwFDF1327_7` of `BSDCubeDerF1327` (generated; see `BSDCubeDerF1327`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1327a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1327_0 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (0 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1327_1 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (400 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1327_2 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (800 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1327_3 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (1200 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1327_4 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (1600 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1327_5 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (2000 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_6 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (2400 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_7 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (2800 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_8 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (3200 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_9 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (3600 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_10 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (4000 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_11 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (4400 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_12 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (4800 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_13 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (5200 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_14 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (5600 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_15 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (6000 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_16 : ∀ i, i < 400 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (6400 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1327_17 : ∀ i, i < 95 → PU gDF1327 (rr 99908974 91025) 1000000 UDF1327 (6800 + i) :=
  chkU_ok gDF1327 (rr 99908974 91025) 1000000 UDF1327 95 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_0 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (0 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1327_1 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (400 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1327_2 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (800 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1327_3 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (1200 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1327_4 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (1600 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1327_5 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (2000 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_6 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (2400 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_7 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (2800 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_8 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (3200 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_9 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (3600 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_10 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (4000 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_11 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (4400 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_12 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (4800 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_13 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (5200 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_14 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (5600 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_15 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (6000 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000)) && decide (Q.Le 0 (pwQ e0DF1327 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_16 : ∀ i, i < 400 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (6400 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000)) && decide (Q.Le 0 (pwQ e0DF1327 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1327_17 : ∀ i, i < 95 → PL gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 (6800 + i) :=
  chkL_ok gDF1327 (rr 99908974 91025) e0DF1327 1000000 LDF1327 95 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99908974 91025) 2000)) && decide (Q.Le 0 (pwQ e0DF1327 2000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 4000)) && decide (Q.Le 0 (pwQ e0DF1327 4000)) && decide (Q.Le 0 (pwQ (rr 99908974 91025) 6000)) && decide (Q.Le 0 (pwQ e0DF1327 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1327_0 : ∀ m, m < 2000 → TbOKF (4 * (-11886271 : ℤ) + 1) trDF1327 stDF1327 pdDF1327 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1327_1 : ∀ i, i < 2000 → TbOKF (4 * (-11886271 : ℤ) + 1) trDF1327 stDF1327 pdDF1327 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1327_2 : ∀ i, i < 2000 → TbOKF (4 * (-11886271 : ℤ) + 1) trDF1327 stDF1327 pdDF1327 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1327_3 : ∀ i, i < 896 → TbOKF (4 * (-11886271 : ℤ) + 1) trDF1327 stDF1327 pdDF1327 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1327_0 : Q.Le XDF1327_0 (LwE gDF1327 UDF1327 LDF1327 ADF1327 250) := by unfold XDF1327_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_1 : Q.Le XDF1327_1 (LwS gDF1327 (UDF1327.drop 251) (LDF1327.drop 251) (ADF1327.drop 251) 251 250 XDF1327_0) := by
  unfold XDF1327_1 XDF1327_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_2 : Q.Le XDF1327_2 (LwS gDF1327 (UDF1327.drop 501) (LDF1327.drop 501) (ADF1327.drop 501) 501 250 XDF1327_1) := by
  unfold XDF1327_2 XDF1327_1; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_3 : Q.Le XDF1327_3 (LwS gDF1327 (UDF1327.drop 751) (LDF1327.drop 751) (ADF1327.drop 751) 751 250 XDF1327_2) := by
  unfold XDF1327_3 XDF1327_2; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_4 : Q.Le XDF1327_4 (LwS gDF1327 (UDF1327.drop 1001) (LDF1327.drop 1001) (ADF1327.drop 1001) 1001 250 XDF1327_3) := by
  unfold XDF1327_4 XDF1327_3; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_5 : Q.Le XDF1327_5 (LwS gDF1327 (UDF1327.drop 1251) (LDF1327.drop 1251) (ADF1327.drop 1251) 1251 250 XDF1327_4) := by
  unfold XDF1327_5 XDF1327_4; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_6 : Q.Le XDF1327_6 (LwS gDF1327 (UDF1327.drop 1501) (LDF1327.drop 1501) (ADF1327.drop 1501) 1501 250 XDF1327_5) := by
  unfold XDF1327_6 XDF1327_5; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1327_7 : Q.Le XDF1327_7 (LwS gDF1327 (UDF1327.drop 1751) (LDF1327.drop 1751) (ADF1327.drop 1751) 1751 250 XDF1327_6) := by
  unfold XDF1327_7 XDF1327_6; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
