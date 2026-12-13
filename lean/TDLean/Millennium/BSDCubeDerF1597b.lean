/-
  TDLean.Millennium.BSDCubeDerF1597b -- kernel checks `tUDF1597_0` … `tLDF1597_10` of `BSDCubeDerF1597` (generated; see `BSDCubeDerF1597`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1597a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1597_0 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (0 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1597_1 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (400 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1597_2 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (800 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1597_3 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (1200 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1597_4 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (1600 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1597_5 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (2000 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_6 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (2400 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_7 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (2800 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_8 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (3200 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_9 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (3600 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_10 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (4000 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_11 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (4400 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_12 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (4800 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_13 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (5200 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_14 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (5600 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_15 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (6000 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_16 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (6400 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_17 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (6800 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_18 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (7200 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_19 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (7600 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_20 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (8000 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_21 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (8400 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_22 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (8800 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_23 : ∀ i, i < 400 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (9200 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1597_24 : ∀ i, i < 357 → PU2 gDF1597 (rr 99924398 75601) 1000000 UDF1597 (9600 + i) :=
  chkU2_ok gDF1597 (rr 99924398 75601) 1000000 UDF1597 357 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 6000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_0 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (0 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1597_1 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (400 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1597_2 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (800 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1597_3 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (1200 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1597_4 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (1600 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1597_5 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (2000 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_6 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (2400 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_7 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (2800 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_8 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (3200 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_9 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (3600 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1597_10 : ∀ i, i < 400 → PL2 gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 (4000 + i) :=
  chkL2_ok gDF1597 (rr 99924398 75601) e0DF1597 1000000 LDF1597 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924398 75601) 2000)) && decide (Q.Le 0 (pwQ e0DF1597 2000)) && decide (Q.Le 0 (pwQ (rr 99924398 75601) 4000)) && decide (Q.Le 0 (pwQ e0DF1597 4000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
