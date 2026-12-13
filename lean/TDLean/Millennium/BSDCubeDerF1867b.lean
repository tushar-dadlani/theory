/-
  TDLean.Millennium.BSDCubeDerF1867b -- kernel checks `tUDF1867_0` … `tLDF1867_9` of `BSDCubeDerF1867` (generated; see `BSDCubeDerF1867`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1867a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1867_0 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (0 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1867_1 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1867_2 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (800 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1867_3 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (1200 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1867_4 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (1600 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1867_5 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (2000 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_6 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (2400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_7 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (2800 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_8 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (3200 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_9 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (3600 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_10 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (4000 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_11 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (4400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_12 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (4800 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_13 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (5200 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_14 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (5600 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_15 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (6000 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_16 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (6400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_17 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (6800 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_18 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (7200 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_19 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (7600 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_20 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (8000 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_21 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (8400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_22 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (8800 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_23 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (9200 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_24 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (9600 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_25 : ∀ i, i < 400 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (10000 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1867_26 : ∀ i, i < 271 → PU2 gDF1867 (rr 99935275 64724) 1000000 UDF1867 (10400 + i) :=
  chkU2_ok gDF1867 (rr 99935275 64724) 1000000 UDF1867 271 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 4000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 6000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 8000)) && decide (Q.Le 0 (pwQ (rr 99935275 64724) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1867_0 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (0 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1867_1 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (400 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1867_2 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (800 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1867_3 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (1200 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1867_4 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (1600 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1867_5 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (2000 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ e0DF1867 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1867_6 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (2400 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ e0DF1867 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1867_7 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (2800 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ e0DF1867 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1867_8 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (3200 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ e0DF1867 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1867_9 : ∀ i, i < 400 → PL2 gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 (3600 + i) :=
  chkL2_ok gDF1867 (rr 99935275 64724) e0DF1867 1000000 LDF1867 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935275 64724) 2000)) && decide (Q.Le 0 (pwQ e0DF1867 2000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
