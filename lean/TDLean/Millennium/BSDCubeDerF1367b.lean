/-
  TDLean.Millennium.BSDCubeDerF1367b -- kernel checks `tUDF1367_0` … `lwFDF1367_2` of `BSDCubeDerF1367` (generated; see `BSDCubeDerF1367`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1367a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1367_0 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (0 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1367_1 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (400 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1367_2 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (800 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1367_3 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (1200 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1367_4 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (1600 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1367_5 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (2000 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_6 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (2400 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_7 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (2800 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_8 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (3200 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_9 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (3600 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_10 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (4000 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_11 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (4400 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_12 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (4800 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_13 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (5200 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_14 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (5600 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_15 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (6000 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_16 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (6400 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_17 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (6800 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_18 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (7200 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_19 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (7600 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_20 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (8000 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_21 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (8400 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_22 : ∀ i, i < 400 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (8800 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1367_23 : ∀ i, i < 34 → PU gDF1367 (rr 99911637 88362) 1000000 UDF1367 (9200 + i) :=
  chkU_ok gDF1367 (rr 99911637 88362) 1000000 UDF1367 34 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_0 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (0 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1367_1 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (400 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1367_2 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (800 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1367_3 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (1200 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1367_4 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (1600 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1367_5 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (2000 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_6 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (2400 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_7 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (2800 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_8 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (3200 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_9 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (3600 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_10 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (4000 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_11 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (4400 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_12 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (4800 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_13 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (5200 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_14 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (5600 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_15 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (6000 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_16 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (6400 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_17 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (6800 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_18 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (7200 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_19 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (7600 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_20 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (8000 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000)) && decide (Q.Le 0 (pwQ e0DF1367 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_21 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (8400 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000)) && decide (Q.Le 0 (pwQ e0DF1367 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_22 : ∀ i, i < 400 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (8800 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000)) && decide (Q.Le 0 (pwQ e0DF1367 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1367_23 : ∀ i, i < 34 → PL gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 (9200 + i) :=
  chkL_ok gDF1367 (rr 99911637 88362) e0DF1367 1000000 LDF1367 34 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99911637 88362) 2000)) && decide (Q.Le 0 (pwQ e0DF1367 2000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 4000)) && decide (Q.Le 0 (pwQ e0DF1367 4000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 6000)) && decide (Q.Le 0 (pwQ e0DF1367 6000)) && decide (Q.Le 0 (pwQ (rr 99911637 88362) 8000)) && decide (Q.Le 0 (pwQ e0DF1367 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1367_0 : ∀ m, m < 2000 → TbOKF (4 * (-12613651 : ℤ) + 1) trDF1367 stDF1367 pdDF1367 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1367_1 : ∀ i, i < 2000 → TbOKF (4 * (-12613651 : ℤ) + 1) trDF1367 stDF1367 pdDF1367 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1367_2 : ∀ i, i < 2000 → TbOKF (4 * (-12613651 : ℤ) + 1) trDF1367 stDF1367 pdDF1367 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1367_3 : ∀ i, i < 2000 → TbOKF (4 * (-12613651 : ℤ) + 1) trDF1367 stDF1367 pdDF1367 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1367_4 : ∀ i, i < 1235 → TbOKF (4 * (-12613651 : ℤ) + 1) trDF1367 stDF1367 pdDF1367 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1367_0 : Q.Le XDF1367_0 (LwE gDF1367 UDF1367 LDF1367 ADF1367 250) := by unfold XDF1367_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_1 : Q.Le XDF1367_1 (LwS gDF1367 (UDF1367.drop 251) (LDF1367.drop 251) (ADF1367.drop 251) 251 250 XDF1367_0) := by
  unfold XDF1367_1 XDF1367_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1367_2 : Q.Le XDF1367_2 (LwS gDF1367 (UDF1367.drop 501) (LDF1367.drop 501) (ADF1367.drop 501) 501 250 XDF1367_1) := by
  unfold XDF1367_2 XDF1367_1; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
