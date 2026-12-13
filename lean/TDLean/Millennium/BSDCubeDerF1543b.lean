/-
  TDLean.Millennium.BSDCubeDerF1543b -- kernel checks `tUDF1543_0` … `tLDF1543_17` of `BSDCubeDerF1543` (generated; see `BSDCubeDerF1543`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1543a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1543_0 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (0 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1543_1 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (400 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1543_2 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (800 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1543_3 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (1200 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1543_4 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (1600 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1543_5 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (2000 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_6 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (2400 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_7 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (2800 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_8 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (3200 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_9 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (3600 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_10 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (4000 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_11 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (4400 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_12 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (4800 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_13 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (5200 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_14 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (5600 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_15 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (6000 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_16 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (6400 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_17 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (6800 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_18 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (7200 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_19 : ∀ i, i < 400 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (7600 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1543_20 : ∀ i, i < 17 → PU2 gDF1543 (rr 99921735 78264) 1000000 UDF1543 (8000 + i) :=
  chkU2_ok gDF1543 (rr 99921735 78264) 1000000 UDF1543 17 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_0 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (0 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1543_1 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (400 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1543_2 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (800 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1543_3 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (1200 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1543_4 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (1600 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1543_5 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (2000 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_6 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (2400 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_7 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (2800 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_8 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (3200 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_9 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (3600 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_10 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (4000 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_11 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (4400 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_12 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (4800 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_13 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (5200 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_14 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (5600 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_15 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (6000 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_16 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (6400 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1543_17 : ∀ i, i < 400 → PL2 gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 (6800 + i) :=
  chkL2_ok gDF1543 (rr 99921735 78264) e0DF1543 1000000 LDF1543 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99921735 78264) 2000)) && decide (Q.Le 0 (pwQ e0DF1543 2000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 4000)) && decide (Q.Le 0 (pwQ e0DF1543 4000)) && decide (Q.Le 0 (pwQ (rr 99921735 78264) 6000)) && decide (Q.Le 0 (pwQ e0DF1543 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
