/-
  TDLean.Millennium.BSDCubeDerF1453b -- kernel checks `tUDF1453_0` … `lwFDF1453_1` of `BSDCubeDerF1453` (generated; see `BSDCubeDerF1453`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1453a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1453_0 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (0 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1453_1 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (400 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1453_2 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (800 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1453_3 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (1200 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1453_4 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (1600 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1453_5 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (2000 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_6 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (2400 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_7 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (2800 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_8 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (3200 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_9 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (3600 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_10 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (4000 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_11 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (4400 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_12 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (4800 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_13 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (5200 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_14 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (5600 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_15 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (6000 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_16 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (6400 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_17 : ∀ i, i < 400 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (6800 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1453_18 : ∀ i, i < 350 → PU gDF1453 (rr 99916852 83147) 1000000 UDF1453 (7200 + i) :=
  chkU_ok gDF1453 (rr 99916852 83147) 1000000 UDF1453 350 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_0 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (0 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1453_1 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (400 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1453_2 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (800 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1453_3 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (1200 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1453_4 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (1600 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1453_5 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (2000 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_6 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (2400 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_7 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (2800 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_8 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (3200 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_9 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (3600 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_10 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (4000 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_11 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (4400 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_12 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (4800 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_13 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (5200 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_14 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (5600 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_15 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (6000 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000)) && decide (Q.Le 0 (pwQ e0DF1453 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_16 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (6400 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000)) && decide (Q.Le 0 (pwQ e0DF1453 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_17 : ∀ i, i < 400 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (6800 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000)) && decide (Q.Le 0 (pwQ e0DF1453 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1453_18 : ∀ i, i < 350 → PL gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 (7200 + i) :=
  chkL_ok gDF1453 (rr 99916852 83147) e0DF1453 1000000 LDF1453 350 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99916852 83147) 2000)) && decide (Q.Le 0 (pwQ e0DF1453 2000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 4000)) && decide (Q.Le 0 (pwQ e0DF1453 4000)) && decide (Q.Le 0 (pwQ (rr 99916852 83147) 6000)) && decide (Q.Le 0 (pwQ e0DF1453 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1453_0 : ∀ m, m < 2000 → TbOKF (4 * (-14250661 : ℤ) + 1) trDF1453 stDF1453 pdDF1453 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1453_1 : ∀ i, i < 2000 → TbOKF (4 * (-14250661 : ℤ) + 1) trDF1453 stDF1453 pdDF1453 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1453_2 : ∀ i, i < 2000 → TbOKF (4 * (-14250661 : ℤ) + 1) trDF1453 stDF1453 pdDF1453 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1453_3 : ∀ i, i < 1551 → TbOKF (4 * (-14250661 : ℤ) + 1) trDF1453 stDF1453 pdDF1453 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1453_0 : Q.Le XDF1453_0 (LwE gDF1453 UDF1453 LDF1453 ADF1453 250) := by unfold XDF1453_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1453_1 : Q.Le XDF1453_1 (LwS gDF1453 (UDF1453.drop 251) (LDF1453.drop 251) (ADF1453.drop 251) 251 250 XDF1453_0) := by
  unfold XDF1453_1 XDF1453_0; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
