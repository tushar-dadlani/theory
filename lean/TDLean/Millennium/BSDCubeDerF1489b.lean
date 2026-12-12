/-
  TDLean.Millennium.BSDCubeDerF1489b -- kernel checks `tUDF1489_0` … `tLDF1489_23` of `BSDCubeDerF1489` (generated; see `BSDCubeDerF1489`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1489a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1489_0 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (0 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1489_1 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1489_2 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1489_3 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (1200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1489_4 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (1600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1489_5 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (2000 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_6 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (2400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_7 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (2800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_8 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (3200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_9 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (3600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_10 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (4000 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_11 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (4400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_12 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (4800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_13 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (5200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_14 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (5600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_15 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (6000 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_16 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (6400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_17 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (6800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_18 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (7200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_19 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (7600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_20 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (8000 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_21 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (8400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_22 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (8800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_23 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (9200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_24 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (9600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_25 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (10000 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_26 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (10400 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_27 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (10800 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_28 : ∀ i, i < 400 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (11200 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1489_29 : ∀ i, i < 5 → PU2 gDF1489 (rr 99918850 81149) 1000000 UDF1489 (11600 + i) :=
  chkU2_ok gDF1489 (rr 99918850 81149) 1000000 UDF1489 5 11600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_0 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (0 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1489_1 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (400 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1489_2 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (800 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1489_3 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (1200 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1489_4 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (1600 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1489_5 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (2000 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_6 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (2400 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_7 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (2800 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_8 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (3200 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_9 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (3600 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_10 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (4000 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_11 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (4400 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_12 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (4800 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_13 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (5200 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_14 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (5600 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_15 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (6000 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_16 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (6400 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_17 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (6800 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_18 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (7200 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_19 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (7600 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_20 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (8000 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ e0DF1489 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_21 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (8400 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ e0DF1489 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_22 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (8800 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ e0DF1489 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1489_23 : ∀ i, i < 400 → PL2 gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 (9200 + i) :=
  chkL2_ok gDF1489 (rr 99918850 81149) e0DF1489 1000000 LDF1489 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99918850 81149) 2000)) && decide (Q.Le 0 (pwQ e0DF1489 2000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 4000)) && decide (Q.Le 0 (pwQ e0DF1489 4000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 6000)) && decide (Q.Le 0 (pwQ e0DF1489 6000)) && decide (Q.Le 0 (pwQ (rr 99918850 81149) 8000)) && decide (Q.Le 0 (pwQ e0DF1489 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
