/-
  TDLean.Millennium.BSDCubeDerF1871c -- kernel checks `tUDF1871_26` … `tLDF1871_22` of `BSDCubeDerF1871` (generated; see `BSDCubeDerF1871`).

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
theorem tUDF1871_26 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (10400 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_27 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (10800 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_28 : ∀ i, i < 400 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (11200 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1871_29 : ∀ i, i < 66 → PU2 gDF1871 (rr 99935496 64503) 1000000 UDF1871 (11600 + i) :=
  chkU2_ok gDF1871 (rr 99935496 64503) 1000000 UDF1871 66 11600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_0 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (0 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1871_1 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (400 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1871_2 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (800 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1871_3 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (1200 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1871_4 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (1600 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1871_5 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (2000 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_6 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (2400 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_7 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (2800 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_8 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (3200 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_9 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (3600 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_10 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (4000 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_11 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (4400 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_12 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (4800 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_13 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (5200 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_14 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (5600 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_15 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (6000 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_16 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (6400 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_17 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (6800 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_18 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (7200 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_19 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (7600 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_20 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (8000 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ e0DF1871 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_21 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (8400 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ e0DF1871 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1871_22 : ∀ i, i < 400 → PL2 gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 (8800 + i) :=
  chkL2_ok gDF1871 (rr 99935496 64503) e0DF1871 1000000 LDF1871 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99935496 64503) 2000)) && decide (Q.Le 0 (pwQ e0DF1871 2000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 4000)) && decide (Q.Le 0 (pwQ e0DF1871 4000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 6000)) && decide (Q.Le 0 (pwQ e0DF1871 6000)) && decide (Q.Le 0 (pwQ (rr 99935496 64503) 8000)) && decide (Q.Le 0 (pwQ e0DF1871 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
