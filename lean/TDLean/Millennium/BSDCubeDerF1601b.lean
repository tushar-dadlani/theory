/-
  TDLean.Millennium.BSDCubeDerF1601b -- kernel checks `tUDF1601_0` … `tLDF1601_18` of `BSDCubeDerF1601` (generated; see `BSDCubeDerF1601`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1601a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1601_0 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (0 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1601_1 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (400 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1601_2 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (800 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1601_3 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (1200 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1601_4 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (1600 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1601_5 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (2000 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_6 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (2400 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_7 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (2800 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_8 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (3200 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_9 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (3600 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_10 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (4000 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_11 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (4400 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_12 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (4800 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_13 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (5200 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_14 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (5600 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_15 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (6000 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_16 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (6400 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_17 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (6800 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_18 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (7200 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_19 : ∀ i, i < 400 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (7600 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1601_20 : ∀ i, i < 319 → PU2 gDF1601 (rr 99924620 75379) 1000000 UDF1601 (8000 + i) :=
  chkU2_ok gDF1601 (rr 99924620 75379) 1000000 UDF1601 319 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_0 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (0 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1601_1 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (400 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1601_2 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (800 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1601_3 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (1200 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1601_4 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (1600 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1601_5 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (2000 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_6 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (2400 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_7 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (2800 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_8 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (3200 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_9 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (3600 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_10 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (4000 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_11 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (4400 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_12 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (4800 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_13 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (5200 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_14 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (5600 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_15 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (6000 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_16 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (6400 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_17 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (6800 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1601_18 : ∀ i, i < 400 → PL2 gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 (7200 + i) :=
  chkL2_ok gDF1601 (rr 99924620 75379) e0DF1601 1000000 LDF1601 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99924620 75379) 2000)) && decide (Q.Le 0 (pwQ e0DF1601 2000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 4000)) && decide (Q.Le 0 (pwQ e0DF1601 4000)) && decide (Q.Le 0 (pwQ (rr 99924620 75379) 6000)) && decide (Q.Le 0 (pwQ e0DF1601 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
