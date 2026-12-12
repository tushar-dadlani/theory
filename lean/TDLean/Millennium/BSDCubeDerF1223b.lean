/-
  TDLean.Millennium.BSDCubeDerF1223b -- kernel checks `tUDF1223_0` … `lwFDF1223_2` of `BSDCubeDerF1223` (generated; see `BSDCubeDerF1223`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1223a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1223_0 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (0 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1223_1 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (400 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1223_2 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (800 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1223_3 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (1200 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1223_4 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (1600 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1223_5 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (2000 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_6 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (2400 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_7 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (2800 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_8 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (3200 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_9 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (3600 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_10 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (4000 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_11 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (4400 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_12 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (4800 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_13 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (5200 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_14 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (5600 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_15 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (6000 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_16 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (6400 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_17 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (6800 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_18 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (7200 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_19 : ∀ i, i < 400 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (7600 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1223_20 : ∀ i, i < 261 → PU gDF1223 (rr 99901207 98792) 1000000 UDF1223 (8000 + i) :=
  chkU_ok gDF1223 (rr 99901207 98792) 1000000 UDF1223 261 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_0 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (0 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1223_1 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (400 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1223_2 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (800 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1223_3 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (1200 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1223_4 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (1600 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1223_5 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (2000 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_6 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (2400 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_7 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (2800 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_8 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (3200 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_9 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (3600 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_10 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (4000 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_11 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (4400 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_12 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (4800 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_13 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (5200 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_14 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (5600 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_15 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (6000 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_16 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (6400 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_17 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (6800 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_18 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (7200 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_19 : ∀ i, i < 400 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (7600 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1223_20 : ∀ i, i < 261 → PL gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 (8000 + i) :=
  chkL_ok gDF1223 (rr 99901207 98792) e0DF1223 1000000 LDF1223 261 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99901207 98792) 2000)) && decide (Q.Le 0 (pwQ e0DF1223 2000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 4000)) && decide (Q.Le 0 (pwQ e0DF1223 4000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 6000)) && decide (Q.Le 0 (pwQ e0DF1223 6000)) && decide (Q.Le 0 (pwQ (rr 99901207 98792) 8000)) && decide (Q.Le 0 (pwQ e0DF1223 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1223_0 : ∀ m, m < 2000 → TbOKF (4 * (-10096171 : ℤ) + 1) trDF1223 stDF1223 pdDF1223 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1223_1 : ∀ i, i < 2000 → TbOKF (4 * (-10096171 : ℤ) + 1) trDF1223 stDF1223 pdDF1223 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1223_2 : ∀ i, i < 2000 → TbOKF (4 * (-10096171 : ℤ) + 1) trDF1223 stDF1223 pdDF1223 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1223_3 : ∀ i, i < 2000 → TbOKF (4 * (-10096171 : ℤ) + 1) trDF1223 stDF1223 pdDF1223 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1223_4 : ∀ i, i < 262 → TbOKF (4 * (-10096171 : ℤ) + 1) trDF1223 stDF1223 pdDF1223 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1223_0 : Q.Le XDF1223_0 (LwE gDF1223 UDF1223 LDF1223 ADF1223 250) := by unfold XDF1223_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_1 : Q.Le XDF1223_1 (LwS gDF1223 (UDF1223.drop 251) (LDF1223.drop 251) (ADF1223.drop 251) 251 250 XDF1223_0) := by
  unfold XDF1223_1 XDF1223_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1223_2 : Q.Le XDF1223_2 (LwS gDF1223 (UDF1223.drop 501) (LDF1223.drop 501) (ADF1223.drop 501) 501 250 XDF1223_1) := by
  unfold XDF1223_2 XDF1223_1; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
