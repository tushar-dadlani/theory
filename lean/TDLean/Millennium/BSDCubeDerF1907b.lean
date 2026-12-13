/-
  TDLean.Millennium.BSDCubeDerF1907b -- kernel checks `tUDF1907_0` … `tLDF1907_9` of `BSDCubeDerF1907` (generated; see `BSDCubeDerF1907`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1907a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1907_0 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (0 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1907_1 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1907_2 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1907_3 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (1200 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1907_4 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (1600 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1907_5 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (2000 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_6 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (2400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_7 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (2800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_8 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (3200 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_9 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (3600 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_10 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (4000 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_11 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (4400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_12 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (4800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_13 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (5200 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_14 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (5600 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_15 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (6000 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_16 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (6400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_17 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (6800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_18 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (7200 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_19 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (7600 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_20 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (8000 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_21 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (8400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_22 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (8800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_23 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (9200 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_24 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (9600 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_25 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (10000 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_26 : ∀ i, i < 400 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (10400 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1907_27 : ∀ i, i < 99 → PU2 gDF1907 (rr 99936717 63282) 1000000 UDF1907 (10800 + i) :=
  chkU2_ok gDF1907 (rr 99936717 63282) 1000000 UDF1907 99 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_0 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (0 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1907_1 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1907_2 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1907_3 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (1200 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1907_4 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (1600 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1907_5 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (2000 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_6 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (2400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_7 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (2800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_8 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (3200 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_9 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (3600 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
