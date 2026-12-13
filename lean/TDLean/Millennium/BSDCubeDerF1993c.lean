/-
  TDLean.Millennium.BSDCubeDerF1993c -- kernel checks `tUDF1993_28` … `tLDF1993_23` of `BSDCubeDerF1993` (generated; see `BSDCubeDerF1993`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1993a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1993_28 : ∀ i, i < 400 → PU2 gDF1993 (rr 99939381 60618) 1000000 UDF1993 (11200 + i) :=
  chkU2_ok gDF1993 (rr 99939381 60618) 1000000 UDF1993 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1993_29 : ∀ i, i < 400 → PU2 gDF1993 (rr 99939381 60618) 1000000 UDF1993 (11600 + i) :=
  chkU2_ok gDF1993 (rr 99939381 60618) 1000000 UDF1993 400 11600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1993_30 : ∀ i, i < 400 → PU2 gDF1993 (rr 99939381 60618) 1000000 UDF1993 (12000 + i) :=
  chkU2_ok gDF1993 (rr 99939381 60618) 1000000 UDF1993 400 12000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 12000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1993_31 : ∀ i, i < 27 → PU2 gDF1993 (rr 99939381 60618) 1000000 UDF1993 (12400 + i) :=
  chkU2_ok gDF1993 (rr 99939381 60618) 1000000 UDF1993 27 12400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 12000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_0 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (0 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1993_1 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1993_2 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1993_3 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (1200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1993_4 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (1600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1993_5 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (2000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_6 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (2400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_7 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (2800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_8 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (3200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_9 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (3600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_10 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (4000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_11 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (4400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_12 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (4800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_13 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (5200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_14 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (5600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_15 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (6000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_16 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (6400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_17 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (6800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_18 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (7200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_19 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (7600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_20 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (8000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_21 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (8400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_22 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (8800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_23 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (9200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
