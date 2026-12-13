/-
  TDLean.Millennium.BSDCubeDerF1759b -- kernel checks `tUDF1759_0` … `tUDF1759_26` of `BSDCubeDerF1759` (generated; see `BSDCubeDerF1759`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1759a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1759_0 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (0 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1759_1 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1759_2 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1759_3 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (1200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1759_4 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (1600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1759_5 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (2000 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_6 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (2400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_7 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (2800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_8 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (3200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_9 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (3600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_10 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (4000 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_11 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (4400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_12 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (4800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_13 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (5200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_14 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (5600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_15 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (6000 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_16 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (6400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_17 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (6800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_18 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (7200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_19 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (7600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_20 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (8000 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_21 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (8400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_22 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (8800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_23 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (9200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_24 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (9600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_25 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (10000 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_26 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (10400 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 10000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
