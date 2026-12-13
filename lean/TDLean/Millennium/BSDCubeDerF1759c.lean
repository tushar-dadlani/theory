/-
  TDLean.Millennium.BSDCubeDerF1759c -- kernel checks `tUDF1759_27` … `tLDF1759_23` of `BSDCubeDerF1759` (generated; see `BSDCubeDerF1759`).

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
theorem tUDF1759_27 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (10800 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_28 : ∀ i, i < 400 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (11200 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1759_29 : ∀ i, i < 282 → PU2 gDF1759 (rr 99931390 68609) 1000000 UDF1759 (11600 + i) :=
  chkU2_ok gDF1759 (rr 99931390 68609) 1000000 UDF1759 282 11600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_0 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (0 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1759_1 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (400 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1759_2 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (800 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1759_3 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (1200 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1759_4 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (1600 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1759_5 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (2000 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_6 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (2400 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_7 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (2800 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_8 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (3200 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_9 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (3600 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_10 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (4000 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_11 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (4400 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_12 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (4800 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_13 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (5200 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_14 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (5600 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_15 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (6000 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_16 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (6400 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_17 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (6800 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_18 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (7200 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_19 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (7600 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_20 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (8000 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ e0DF1759 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_21 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (8400 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ e0DF1759 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_22 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (8800 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ e0DF1759 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1759_23 : ∀ i, i < 400 → PL2 gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 (9200 + i) :=
  chkL2_ok gDF1759 (rr 99931390 68609) e0DF1759 1000000 LDF1759 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99931390 68609) 2000)) && decide (Q.Le 0 (pwQ e0DF1759 2000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 4000)) && decide (Q.Le 0 (pwQ e0DF1759 4000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 6000)) && decide (Q.Le 0 (pwQ e0DF1759 6000)) && decide (Q.Le 0 (pwQ (rr 99931390 68609) 8000)) && decide (Q.Le 0 (pwQ e0DF1759 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
