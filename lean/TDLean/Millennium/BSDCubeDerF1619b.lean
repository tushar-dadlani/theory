/-
  TDLean.Millennium.BSDCubeDerF1619b -- kernel checks `tUDF1619_0` … `tLDF1619_10` of `BSDCubeDerF1619` (generated; see `BSDCubeDerF1619`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1619a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1619_0 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (0 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1619_1 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (400 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1619_2 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (800 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1619_3 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (1200 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1619_4 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (1600 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1619_5 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (2000 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_6 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (2400 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_7 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (2800 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_8 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (3200 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_9 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (3600 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_10 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (4000 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_11 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (4400 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_12 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (4800 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_13 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (5200 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_14 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (5600 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_15 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (6000 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_16 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (6400 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_17 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (6800 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_18 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (7200 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_19 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (7600 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_20 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (8000 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_21 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (8400 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_22 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (8800 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_23 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (9200 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_24 : ∀ i, i < 400 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (9600 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1619_25 : ∀ i, i < 95 → PU2 gDF1619 (rr 99925397 74602) 1000000 UDF1619 (10000 + i) :=
  chkU2_ok gDF1619 (rr 99925397 74602) 1000000 UDF1619 95 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 6000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 8000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_0 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (0 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1619_1 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (400 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1619_2 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (800 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1619_3 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (1200 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1619_4 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (1600 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1619_5 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (2000 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_6 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (2400 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_7 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (2800 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_8 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (3200 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_9 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (3600 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1619_10 : ∀ i, i < 400 → PL2 gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 (4000 + i) :=
  chkL2_ok gDF1619 (rr 99925397 74602) e0DF1619 1000000 LDF1619 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99925397 74602) 2000)) && decide (Q.Le 0 (pwQ e0DF1619 2000)) && decide (Q.Le 0 (pwQ (rr 99925397 74602) 4000)) && decide (Q.Le 0 (pwQ e0DF1619 4000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
