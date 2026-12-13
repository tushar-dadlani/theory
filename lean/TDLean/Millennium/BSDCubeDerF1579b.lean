/-
  TDLean.Millennium.BSDCubeDerF1579b -- kernel checks `tUDF1579_0` … `tLDF1579_18` of `BSDCubeDerF1579` (generated; see `BSDCubeDerF1579`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1579a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1579_0 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (0 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1579_1 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (400 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1579_2 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (800 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1579_3 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (1200 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1579_4 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (1600 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1579_5 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (2000 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_6 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (2400 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_7 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (2800 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_8 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (3200 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_9 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (3600 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_10 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (4000 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_11 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (4400 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_12 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (4800 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_13 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (5200 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_14 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (5600 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_15 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (6000 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_16 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (6400 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_17 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (6800 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_18 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (7200 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_19 : ∀ i, i < 400 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (7600 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1579_20 : ∀ i, i < 204 → PU2 gDF1579 (rr 99923510 76489) 1000000 UDF1579 (8000 + i) :=
  chkU2_ok gDF1579 (rr 99923510 76489) 1000000 UDF1579 204 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_0 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (0 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1579_1 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (400 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1579_2 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (800 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1579_3 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (1200 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1579_4 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (1600 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1579_5 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (2000 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_6 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (2400 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_7 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (2800 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_8 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (3200 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_9 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (3600 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_10 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (4000 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_11 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (4400 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_12 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (4800 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_13 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (5200 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_14 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (5600 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_15 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (6000 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_16 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (6400 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_17 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (6800 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1579_18 : ∀ i, i < 400 → PL2 gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 (7200 + i) :=
  chkL2_ok gDF1579 (rr 99923510 76489) e0DF1579 1000000 LDF1579 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923510 76489) 2000)) && decide (Q.Le 0 (pwQ e0DF1579 2000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 4000)) && decide (Q.Le 0 (pwQ e0DF1579 4000)) && decide (Q.Le 0 (pwQ (rr 99923510 76489) 6000)) && decide (Q.Le 0 (pwQ e0DF1579 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
