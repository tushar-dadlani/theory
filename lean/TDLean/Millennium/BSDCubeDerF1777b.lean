/-
  TDLean.Millennium.BSDCubeDerF1777b -- kernel checks `tUDF1777_0` … `tLDF1777_10` of `BSDCubeDerF1777` (generated; see `BSDCubeDerF1777`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1777a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1777_0 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (0 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1777_1 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (400 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1777_2 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (800 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1777_3 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (1200 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1777_4 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (1600 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1777_5 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (2000 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_6 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (2400 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_7 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (2800 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_8 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (3200 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_9 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (3600 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_10 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (4000 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_11 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (4400 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_12 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (4800 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_13 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (5200 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_14 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (5600 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_15 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (6000 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_16 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (6400 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_17 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (6800 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_18 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (7200 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_19 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (7600 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_20 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (8000 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_21 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (8400 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_22 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (8800 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_23 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (9200 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_24 : ∀ i, i < 400 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (9600 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1777_25 : ∀ i, i < 156 → PU2 gDF1777 (rr 99932056 67943) 1000000 UDF1777 (10000 + i) :=
  chkU2_ok gDF1777 (rr 99932056 67943) 1000000 UDF1777 156 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 6000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 8000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_0 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (0 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1777_1 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (400 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1777_2 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (800 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1777_3 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (1200 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1777_4 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (1600 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1777_5 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (2000 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_6 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (2400 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_7 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (2800 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_8 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (3200 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_9 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (3600 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1777_10 : ∀ i, i < 400 → PL2 gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 (4000 + i) :=
  chkL2_ok gDF1777 (rr 99932056 67943) e0DF1777 1000000 LDF1777 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99932056 67943) 2000)) && decide (Q.Le 0 (pwQ e0DF1777 2000)) && decide (Q.Le 0 (pwQ (rr 99932056 67943) 4000)) && decide (Q.Le 0 (pwQ e0DF1777 4000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
