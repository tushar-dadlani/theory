/-
  TDLean.Millennium.BSDCubeDerF1439b -- kernel checks `tUDF1439_0` … `lwFDF1439_1` of `BSDCubeDerF1439` (generated; see `BSDCubeDerF1439`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1439a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1439_0 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (0 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1439_1 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (400 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1439_2 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (800 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1439_3 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (1200 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1439_4 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (1600 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1439_5 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (2000 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_6 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (2400 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_7 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (2800 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_8 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (3200 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_9 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (3600 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_10 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (4000 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_11 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (4400 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_12 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (4800 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_13 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (5200 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_14 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (5600 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_15 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (6000 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_16 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (6400 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_17 : ∀ i, i < 400 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (6800 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1439_18 : ∀ i, i < 277 → PU gDF1439 (rr 99916075 83924) 1000000 UDF1439 (7200 + i) :=
  chkU_ok gDF1439 (rr 99916075 83924) 1000000 UDF1439 277 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_0 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (0 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1439_1 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (400 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1439_2 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (800 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1439_3 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (1200 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1439_4 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (1600 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1439_5 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (2000 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_6 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (2400 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_7 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (2800 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_8 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (3200 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_9 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (3600 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_10 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (4000 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_11 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (4400 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_12 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (4800 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_13 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (5200 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_14 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (5600 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_15 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (6000 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000)) && decide (Q.Le 0 (pwQ e0DF1439 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_16 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (6400 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000)) && decide (Q.Le 0 (pwQ e0DF1439 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_17 : ∀ i, i < 400 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (6800 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000)) && decide (Q.Le 0 (pwQ e0DF1439 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1439_18 : ∀ i, i < 277 → PL gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 (7200 + i) :=
  chkL_ok gDF1439 (rr 99916075 83924) e0DF1439 1000000 LDF1439 277 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916075 83924) 2000)) && decide (Q.Le 0 (pwQ e0DF1439 2000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 4000)) && decide (Q.Le 0 (pwQ e0DF1439 4000)) && decide (Q.Le 0 (pwQ (rr 99916075 83924) 6000)) && decide (Q.Le 0 (pwQ e0DF1439 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1439_0 : ∀ m, m < 2000 → TbOKF (4 * (-13977367 : ℤ) + 1) trDF1439 stDF1439 pdDF1439 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1439_1 : ∀ i, i < 2000 → TbOKF (4 * (-13977367 : ℤ) + 1) trDF1439 stDF1439 pdDF1439 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1439_2 : ∀ i, i < 2000 → TbOKF (4 * (-13977367 : ℤ) + 1) trDF1439 stDF1439 pdDF1439 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1439_3 : ∀ i, i < 1478 → TbOKF (4 * (-13977367 : ℤ) + 1) trDF1439 stDF1439 pdDF1439 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1439_0 : Q.Le XDF1439_0 (LwE gDF1439 UDF1439 LDF1439 ADF1439 250) := by unfold XDF1439_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1439_1 : Q.Le XDF1439_1 (LwS gDF1439 (UDF1439.drop 251) (LDF1439.drop 251) (ADF1439.drop 251) 251 250 XDF1439_0) := by
  unfold XDF1439_1 XDF1439_0; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
