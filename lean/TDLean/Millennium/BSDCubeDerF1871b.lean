/-
  TDLean.Millennium.BSDCubeDerF1871b -- kernel checks `tUDF1871_0` … `tUDF1871_25` of `BSDCubeDerF1871` (generated; see `BSDCubeDerF1871`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1871a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1871_0 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (0 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1871_1 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1871_2 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1871_3 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (1200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1871_4 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (1600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1871_5 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (2000 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_6 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (2400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_7 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (2800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_8 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (3200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_9 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (3600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_10 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (4000 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_11 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (4400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_12 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (4800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_13 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (5200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_14 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (5600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_15 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (6000 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_16 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (6400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_17 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (6800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_18 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (7200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_19 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (7600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_20 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (8000 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_21 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (8400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_22 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (8800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_23 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (9200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_24 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (9600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_25 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (10000 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 10000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
