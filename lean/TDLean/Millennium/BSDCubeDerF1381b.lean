/-
  TDLean.Millennium.BSDCubeDerF1381b -- kernel checks `tUDF1381_0` … `lwFDF1381_2` of `BSDCubeDerF1381` (generated; see `BSDCubeDerF1381`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1381a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1381_0 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (0 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1381_1 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (400 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1381_2 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (800 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1381_3 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (1200 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1381_4 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (1600 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1381_5 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (2000 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_6 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (2400 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_7 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (2800 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_8 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (3200 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_9 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (3600 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_10 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (4000 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_11 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (4400 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_12 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (4800 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_13 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (5200 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_14 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (5600 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_15 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (6000 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_16 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (6400 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_17 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (6800 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_18 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (7200 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_19 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (7600 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_20 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (8000 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_21 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (8400 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_22 : ∀ i, i < 400 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (8800 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1381_23 : ∀ i, i < 128 → PU gDF1381 (rr 99912525 87474) 1000000 UDF1381 (9200 + i) :=
  chkU_ok gDF1381 (rr 99912525 87474) 1000000 UDF1381 128 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_0 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (0 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1381_1 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (400 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1381_2 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (800 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1381_3 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (1200 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1381_4 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (1600 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1381_5 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (2000 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_6 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (2400 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_7 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (2800 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_8 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (3200 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_9 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (3600 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_10 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (4000 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_11 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (4400 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_12 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (4800 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_13 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (5200 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_14 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (5600 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_15 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (6000 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_16 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (6400 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_17 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (6800 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_18 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (7200 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_19 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (7600 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_20 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (8000 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000)) && decide (Q.Le 0 (pwQ e0DF1381 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_21 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (8400 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000)) && decide (Q.Le 0 (pwQ e0DF1381 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_22 : ∀ i, i < 400 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (8800 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000)) && decide (Q.Le 0 (pwQ e0DF1381 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1381_23 : ∀ i, i < 128 → PL gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 (9200 + i) :=
  chkL_ok gDF1381 (rr 99912525 87474) e0DF1381 1000000 LDF1381 128 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99912525 87474) 2000)) && decide (Q.Le 0 (pwQ e0DF1381 2000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 4000)) && decide (Q.Le 0 (pwQ e0DF1381 4000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 6000)) && decide (Q.Le 0 (pwQ e0DF1381 6000)) && decide (Q.Le 0 (pwQ (rr 99912525 87474) 8000)) && decide (Q.Le 0 (pwQ e0DF1381 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1381_0 : ∀ m, m < 2000 → TbOKF (4 * (-12873337 : ℤ) + 1) trDF1381 stDF1381 pdDF1381 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1381_1 : ∀ i, i < 2000 → TbOKF (4 * (-12873337 : ℤ) + 1) trDF1381 stDF1381 pdDF1381 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1381_2 : ∀ i, i < 2000 → TbOKF (4 * (-12873337 : ℤ) + 1) trDF1381 stDF1381 pdDF1381 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1381_3 : ∀ i, i < 2000 → TbOKF (4 * (-12873337 : ℤ) + 1) trDF1381 stDF1381 pdDF1381 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1381_4 : ∀ i, i < 1329 → TbOKF (4 * (-12873337 : ℤ) + 1) trDF1381 stDF1381 pdDF1381 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1381_0 : Q.Le XDF1381_0 (LwE gDF1381 UDF1381 LDF1381 ADF1381 250) := by unfold XDF1381_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_1 : Q.Le XDF1381_1 (LwS gDF1381 (UDF1381.drop 251) (LDF1381.drop 251) (ADF1381.drop 251) 251 250 XDF1381_0) := by
  unfold XDF1381_1 XDF1381_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1381_2 : Q.Le XDF1381_2 (LwS gDF1381 (UDF1381.drop 501) (LDF1381.drop 501) (ADF1381.drop 501) 501 250 XDF1381_1) := by
  unfold XDF1381_2 XDF1381_1; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
