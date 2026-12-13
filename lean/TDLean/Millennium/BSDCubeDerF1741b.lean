/-
  TDLean.Millennium.BSDCubeDerF1741b -- kernel checks `tUDF1741_0` … `tLDF1741_10` of `BSDCubeDerF1741` (generated; see `BSDCubeDerF1741`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1741a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1741_0 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (0 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1741_1 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (400 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1741_2 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (800 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1741_3 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (1200 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1741_4 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (1600 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1741_5 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (2000 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_6 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (2400 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_7 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (2800 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_8 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (3200 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_9 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (3600 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_10 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (4000 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_11 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (4400 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_12 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (4800 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_13 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (5200 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_14 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (5600 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_15 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (6000 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_16 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (6400 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_17 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (6800 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_18 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (7200 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_19 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (7600 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_20 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (8000 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_21 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (8400 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_22 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (8800 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_23 : ∀ i, i < 400 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (9200 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1741_24 : ∀ i, i < 351 → PU2 gDF1741 (rr 99930613 69386) 1000000 UDF1741 (9600 + i) :=
  chkU2_ok gDF1741 (rr 99930613 69386) 1000000 UDF1741 351 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 6000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_0 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (0 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1741_1 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (400 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1741_2 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (800 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1741_3 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (1200 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1741_4 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (1600 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1741_5 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (2000 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_6 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (2400 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_7 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (2800 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_8 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (3200 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_9 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (3600 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1741_10 : ∀ i, i < 400 → PL2 gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 (4000 + i) :=
  chkL2_ok gDF1741 (rr 99930613 69386) e0DF1741 1000000 LDF1741 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99930613 69386) 2000)) && decide (Q.Le 0 (pwQ e0DF1741 2000)) && decide (Q.Le 0 (pwQ (rr 99930613 69386) 4000)) && decide (Q.Le 0 (pwQ e0DF1741 4000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
