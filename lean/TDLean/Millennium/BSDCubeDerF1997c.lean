/-
  TDLean.Millennium.BSDCubeDerF1997c -- kernel checks `tUDF1997_26` … `tLDF1997_22` of `BSDCubeDerF1997` (generated; see `BSDCubeDerF1997`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1997a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1997_26 : ∀ i, i < 400 → PU2 gDF1997 (rr 99939492 60507) 1000000 UDF1997 (10400 + i) :=
  chkU2_ok gDF1997 (rr 99939492 60507) 1000000 UDF1997 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1997_27 : ∀ i, i < 400 → PU2 gDF1997 (rr 99939492 60507) 1000000 UDF1997 (10800 + i) :=
  chkU2_ok gDF1997 (rr 99939492 60507) 1000000 UDF1997 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1997_28 : ∀ i, i < 214 → PU2 gDF1997 (rr 99939492 60507) 1000000 UDF1997 (11200 + i) :=
  chkU2_ok gDF1997 (rr 99939492 60507) 1000000 UDF1997 214 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_0 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (0 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1997_1 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (400 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1997_2 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (800 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1997_3 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (1200 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1997_4 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (1600 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1997_5 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (2000 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_6 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (2400 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_7 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (2800 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_8 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (3200 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_9 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (3600 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_10 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (4000 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_11 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (4400 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_12 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (4800 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_13 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (5200 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_14 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (5600 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_15 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (6000 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_16 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (6400 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_17 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (6800 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_18 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (7200 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_19 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (7600 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_20 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (8000 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ e0DF1997 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_21 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (8400 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ e0DF1997 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1997_22 : ∀ i, i < 400 → PL2 gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 (8800 + i) :=
  chkL2_ok gDF1997 (rr 99939492 60507) e0DF1997 1000000 LDF1997 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939492 60507) 2000)) && decide (Q.Le 0 (pwQ e0DF1997 2000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 4000)) && decide (Q.Le 0 (pwQ e0DF1997 4000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 6000)) && decide (Q.Le 0 (pwQ e0DF1997 6000)) && decide (Q.Le 0 (pwQ (rr 99939492 60507) 8000)) && decide (Q.Le 0 (pwQ e0DF1997 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
