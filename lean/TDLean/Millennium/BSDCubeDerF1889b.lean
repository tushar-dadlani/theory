/-
  TDLean.Millennium.BSDCubeDerF1889b -- kernel checks `tUDF1889_0` … `tUDF1889_28` of `BSDCubeDerF1889` (generated; see `BSDCubeDerF1889`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1889a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1889_0 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (0 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1889_1 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1889_2 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1889_3 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (1200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1889_4 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (1600 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1889_5 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (2000 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_6 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (2400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_7 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (2800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_8 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (3200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_9 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (3600 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_10 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (4000 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_11 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (4400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_12 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (4800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_13 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (5200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_14 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (5600 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_15 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (6000 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_16 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (6400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_17 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (6800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_18 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (7200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_19 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (7600 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_20 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (8000 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_21 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (8400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_22 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (8800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_23 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (9200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_24 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (9600 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_25 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (10000 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_26 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (10400 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_27 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (10800 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1889_28 : ∀ i, i < 400 → PU2 gDF1889 (rr 99936051 63948) 1000000 UDF1889 (11200 + i) :=
  chkU2_ok gDF1889 (rr 99936051 63948) 1000000 UDF1889 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936051 63948) 2000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 4000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 6000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 8000)) && decide (Q.Le 0 (pwQ (rr 99936051 63948) 10000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
