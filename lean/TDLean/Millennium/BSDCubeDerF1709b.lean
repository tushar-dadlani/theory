/-
  TDLean.Millennium.BSDCubeDerF1709b -- kernel checks `tUDF1709_0` … `tLDF1709_9` of `BSDCubeDerF1709` (generated; see `BSDCubeDerF1709`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1709a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1709_0 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (0 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1709_1 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1709_2 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (800 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1709_3 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (1200 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1709_4 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (1600 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1709_5 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (2000 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_6 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (2400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_7 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (2800 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_8 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (3200 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_9 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (3600 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_10 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (4000 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_11 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (4400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_12 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (4800 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_13 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (5200 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_14 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (5600 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_15 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (6000 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_16 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (6400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_17 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (6800 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_18 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (7200 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_19 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (7600 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_20 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (8000 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_21 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (8400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_22 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (8800 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_23 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (9200 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_24 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (9600 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_25 : ∀ i, i < 400 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (10000 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1709_26 : ∀ i, i < 256 → PU2 gDF1709 (rr 99929281 70718) 1000000 UDF1709 (10400 + i) :=
  chkU2_ok gDF1709 (rr 99929281 70718) 1000000 UDF1709 256 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_0 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (0 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1709_1 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1709_2 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (800 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1709_3 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (1200 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1709_4 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (1600 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1709_5 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (2000 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_6 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (2400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_7 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (2800 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_8 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (3200 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_9 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (3600 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
