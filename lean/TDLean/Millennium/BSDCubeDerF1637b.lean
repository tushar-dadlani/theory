/-
  TDLean.Millennium.BSDCubeDerF1637b -- kernel checks `tUDF1637_0` … `tLDF1637_10` of `BSDCubeDerF1637` (generated; see `BSDCubeDerF1637`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1637a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1637_0 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (0 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1637_1 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (400 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1637_2 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (800 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1637_3 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (1200 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1637_4 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (1600 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1637_5 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (2000 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_6 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (2400 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_7 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (2800 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_8 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (3200 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_9 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (3600 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_10 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (4000 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_11 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (4400 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_12 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (4800 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_13 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (5200 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_14 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (5600 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_15 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (6000 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_16 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (6400 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_17 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (6800 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_18 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (7200 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_19 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (7600 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_20 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (8000 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_21 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (8400 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_22 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (8800 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_23 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (9200 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_24 : ∀ i, i < 400 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (9600 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1637_25 : ∀ i, i < 207 → PU2 gDF1637 (rr 99926174 73825) 1000000 UDF1637 (10000 + i) :=
  chkU2_ok gDF1637 (rr 99926174 73825) 1000000 UDF1637 207 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 6000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 8000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_0 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (0 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1637_1 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (400 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1637_2 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (800 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1637_3 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (1200 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1637_4 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (1600 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1637_5 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (2000 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_6 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (2400 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_7 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (2800 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_8 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (3200 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_9 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (3600 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1637_10 : ∀ i, i < 400 → PL2 gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 (4000 + i) :=
  chkL2_ok gDF1637 (rr 99926174 73825) e0DF1637 1000000 LDF1637 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99926174 73825) 2000)) && decide (Q.Le 0 (pwQ e0DF1637 2000)) && decide (Q.Le 0 (pwQ (rr 99926174 73825) 4000)) && decide (Q.Le 0 (pwQ e0DF1637 4000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
