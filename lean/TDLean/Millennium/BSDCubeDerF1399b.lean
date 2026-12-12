/-
  TDLean.Millennium.BSDCubeDerF1399b -- kernel checks `tUDF1399_0` … `lwFDF1399_1` of `BSDCubeDerF1399` (generated; see `BSDCubeDerF1399`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1399a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1399_0 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (0 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1399_1 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (400 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1399_2 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (800 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1399_3 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (1200 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1399_4 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (1600 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1399_5 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (2000 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_6 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (2400 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_7 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (2800 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_8 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (3200 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_9 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (3600 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_10 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (4000 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_11 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (4400 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_12 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (4800 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_13 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (5200 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_14 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (5600 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_15 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (6000 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_16 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (6400 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_17 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (6800 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_18 : ∀ i, i < 400 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (7200 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1399_19 : ∀ i, i < 396 → PU gDF1399 (rr 99913634 86365) 1000000 UDF1399 (7600 + i) :=
  chkU_ok gDF1399 (rr 99913634 86365) 1000000 UDF1399 396 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_0 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (0 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1399_1 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (400 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1399_2 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (800 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1399_3 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (1200 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1399_4 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (1600 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1399_5 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (2000 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_6 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (2400 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_7 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (2800 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_8 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (3200 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_9 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (3600 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_10 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (4000 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_11 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (4400 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_12 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (4800 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_13 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (5200 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_14 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (5600 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_15 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (6000 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000)) && decide (Q.Le 0 (pwQ e0DF1399 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_16 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (6400 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000)) && decide (Q.Le 0 (pwQ e0DF1399 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_17 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (6800 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000)) && decide (Q.Le 0 (pwQ e0DF1399 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_18 : ∀ i, i < 400 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (7200 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000)) && decide (Q.Le 0 (pwQ e0DF1399 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1399_19 : ∀ i, i < 396 → PL gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 (7600 + i) :=
  chkL_ok gDF1399 (rr 99913634 86365) e0DF1399 1000000 LDF1399 396 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99913634 86365) 2000)) && decide (Q.Le 0 (pwQ e0DF1399 2000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 4000)) && decide (Q.Le 0 (pwQ e0DF1399 4000)) && decide (Q.Le 0 (pwQ (rr 99913634 86365) 6000)) && decide (Q.Le 0 (pwQ e0DF1399 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1399_0 : ∀ m, m < 2000 → TbOKF (4 * (-13211107 : ℤ) + 1) trDF1399 stDF1399 pdDF1399 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1399_1 : ∀ i, i < 2000 → TbOKF (4 * (-13211107 : ℤ) + 1) trDF1399 stDF1399 pdDF1399 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1399_2 : ∀ i, i < 2000 → TbOKF (4 * (-13211107 : ℤ) + 1) trDF1399 stDF1399 pdDF1399 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1399_3 : ∀ i, i < 1997 → TbOKF (4 * (-13211107 : ℤ) + 1) trDF1399 stDF1399 pdDF1399 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1399_0 : Q.Le XDF1399_0 (LwE gDF1399 UDF1399 LDF1399 ADF1399 250) := by unfold XDF1399_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1399_1 : Q.Le XDF1399_1 (LwS gDF1399 (UDF1399.drop 251) (LDF1399.drop 251) (ADF1399.drop 251) 251 250 XDF1399_0) := by
  unfold XDF1399_1 XDF1399_0; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
