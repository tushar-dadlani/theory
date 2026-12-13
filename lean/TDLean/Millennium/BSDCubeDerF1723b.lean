/-
  TDLean.Millennium.BSDCubeDerF1723b -- kernel checks `tUDF1723_0` … `tLDF1723_9` of `BSDCubeDerF1723` (generated; see `BSDCubeDerF1723`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1723a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1723_0 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (0 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1723_1 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1723_2 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (800 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1723_3 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (1200 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1723_4 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (1600 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1723_5 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (2000 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_6 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (2400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_7 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (2800 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_8 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (3200 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_9 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (3600 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_10 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (4000 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_11 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (4400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_12 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (4800 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_13 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (5200 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_14 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (5600 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_15 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (6000 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_16 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (6400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_17 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (6800 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_18 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (7200 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_19 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (7600 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_20 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (8000 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_21 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (8400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_22 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (8800 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_23 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (9200 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_24 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (9600 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_25 : ∀ i, i < 400 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (10000 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1723_26 : ∀ i, i < 343 → PU2 gDF1723 (rr 99929947 70052) 1000000 UDF1723 (10400 + i) :=
  chkU2_ok gDF1723 (rr 99929947 70052) 1000000 UDF1723 343 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 4000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 6000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 8000)) && decide (Q.Le 0 (pwQ (rr 99929947 70052) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1723_0 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (0 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1723_1 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (400 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1723_2 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (800 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1723_3 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (1200 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1723_4 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (1600 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1723_5 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (2000 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ e0DF1723 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1723_6 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (2400 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ e0DF1723 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1723_7 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (2800 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ e0DF1723 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1723_8 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (3200 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ e0DF1723 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1723_9 : ∀ i, i < 400 → PL2 gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 (3600 + i) :=
  chkL2_ok gDF1723 (rr 99929947 70052) e0DF1723 1000000 LDF1723 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929947 70052) 2000)) && decide (Q.Le 0 (pwQ e0DF1723 2000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
