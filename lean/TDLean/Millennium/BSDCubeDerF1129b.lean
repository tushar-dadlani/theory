/-
  TDLean.Millennium.BSDCubeDerF1129b -- kernel checks `tUDF1129_0` … `lwFDF1129_1` of `BSDCubeDerF1129` (generated; see `BSDCubeDerF1129`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1129a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1129_0 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (0 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1129_1 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (400 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1129_2 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (800 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1129_3 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (1200 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1129_4 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (1600 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1129_5 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (2000 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_6 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (2400 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_7 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (2800 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_8 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (3200 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_9 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (3600 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_10 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (4000 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_11 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (4400 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_12 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (4800 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_13 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (5200 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_14 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (5600 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_15 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (6000 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_16 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (6400 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_17 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (6800 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_18 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (7200 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_19 : ∀ i, i < 400 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (7600 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1129_20 : ∀ i, i < 213 → PU2 gDF1129 (rr 99892997 107002) 1000000 UDF1129 (8000 + i) :=
  chkU2_ok gDF1129 (rr 99892997 107002) 1000000 UDF1129 213 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_0 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (0 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1129_1 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (400 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1129_2 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (800 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1129_3 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (1200 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1129_4 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (1600 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1129_5 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (2000 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_6 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (2400 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_7 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (2800 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_8 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (3200 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_9 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (3600 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_10 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (4000 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_11 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (4400 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_12 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (4800 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_13 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (5200 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_14 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (5600 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_15 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (6000 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_16 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (6400 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_17 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (6800 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_18 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (7200 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_19 : ∀ i, i < 400 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (7600 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1129_20 : ∀ i, i < 213 → PL2 gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 (8000 + i) :=
  chkL2_ok gDF1129 (rr 99892997 107002) e0DF1129 1000000 LDF1129 213 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99892997 107002) 2000)) && decide (Q.Le 0 (pwQ e0DF1129 2000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 4000)) && decide (Q.Le 0 (pwQ e0DF1129 4000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 6000)) && decide (Q.Le 0 (pwQ e0DF1129 6000)) && decide (Q.Le 0 (pwQ (rr 99892997 107002) 8000)) && decide (Q.Le 0 (pwQ e0DF1129 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1129_0 : ∀ m, m < 2000 → TbOKF (4 * (-8603827 : ℤ) + 1) trDF1129 stDF1129 pdDF1129 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1129_1 : ∀ i, i < 2000 → TbOKF (4 * (-8603827 : ℤ) + 1) trDF1129 stDF1129 pdDF1129 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1129_2 : ∀ i, i < 2000 → TbOKF (4 * (-8603827 : ℤ) + 1) trDF1129 stDF1129 pdDF1129 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1129_3 : ∀ i, i < 2000 → TbOKF (4 * (-8603827 : ℤ) + 1) trDF1129 stDF1129 pdDF1129 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1129_4 : ∀ i, i < 214 → TbOKF (4 * (-8603827 : ℤ) + 1) trDF1129 stDF1129 pdDF1129 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1129_0 : Q.Le XDF1129_0 (LwE gDF1129 UDF1129 LDF1129 ADF1129 250) := by unfold XDF1129_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1129_1 : Q.Le XDF1129_1 (LwS gDF1129 (UDF1129.drop 251) (LDF1129.drop 251) (ADF1129.drop 251) 251 250 XDF1129_0) := by
  unfold XDF1129_1 XDF1129_0; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
