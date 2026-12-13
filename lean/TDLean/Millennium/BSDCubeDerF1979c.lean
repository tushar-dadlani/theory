/-
  TDLean.Millennium.BSDCubeDerF1979c -- kernel checks `tUDF1979_26` … `tLDF1979_22` of `BSDCubeDerF1979` (generated; see `BSDCubeDerF1979`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1979a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1979_26 : ∀ i, i < 400 → PU2 gDF1979 (rr 99938937 61062) 1000000 UDF1979 (10400 + i) :=
  chkU2_ok gDF1979 (rr 99938937 61062) 1000000 UDF1979 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1979_27 : ∀ i, i < 400 → PU2 gDF1979 (rr 99938937 61062) 1000000 UDF1979 (10800 + i) :=
  chkU2_ok gDF1979 (rr 99938937 61062) 1000000 UDF1979 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1979_28 : ∀ i, i < 111 → PU2 gDF1979 (rr 99938937 61062) 1000000 UDF1979 (11200 + i) :=
  chkU2_ok gDF1979 (rr 99938937 61062) 1000000 UDF1979 111 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_0 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (0 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1979_1 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (400 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1979_2 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (800 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1979_3 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (1200 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1979_4 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (1600 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1979_5 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (2000 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_6 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (2400 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_7 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (2800 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_8 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (3200 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_9 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (3600 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_10 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (4000 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_11 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (4400 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_12 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (4800 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_13 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (5200 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_14 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (5600 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_15 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (6000 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_16 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (6400 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_17 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (6800 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_18 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (7200 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_19 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (7600 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_20 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (8000 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ e0DF1979 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_21 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (8400 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ e0DF1979 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1979_22 : ∀ i, i < 400 → PL2 gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 (8800 + i) :=
  chkL2_ok gDF1979 (rr 99938937 61062) e0DF1979 1000000 LDF1979 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99938937 61062) 2000)) && decide (Q.Le 0 (pwQ e0DF1979 2000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 4000)) && decide (Q.Le 0 (pwQ e0DF1979 4000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 6000)) && decide (Q.Le 0 (pwQ e0DF1979 6000)) && decide (Q.Le 0 (pwQ (rr 99938937 61062) 8000)) && decide (Q.Le 0 (pwQ e0DF1979 8000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
