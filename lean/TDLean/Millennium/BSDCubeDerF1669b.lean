/-
  TDLean.Millennium.BSDCubeDerF1669b -- kernel checks `tUDF1669_0` … `tLDF1669_17` of `BSDCubeDerF1669` (generated; see `BSDCubeDerF1669`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1669a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1669_0 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (0 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1669_1 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (400 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1669_2 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (800 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1669_3 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (1200 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1669_4 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (1600 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1669_5 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (2000 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_6 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (2400 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_7 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (2800 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_8 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (3200 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_9 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (3600 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_10 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (4000 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_11 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (4400 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_12 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (4800 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_13 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (5200 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_14 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (5600 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_15 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (6000 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_16 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (6400 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_17 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (6800 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_18 : ∀ i, i < 400 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (7200 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1669_19 : ∀ i, i < 205 → PU2 gDF1669 (rr 99927617 72382) 1000000 UDF1669 (7600 + i) :=
  chkU2_ok gDF1669 (rr 99927617 72382) 1000000 UDF1669 205 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_0 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (0 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1669_1 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (400 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1669_2 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (800 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1669_3 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (1200 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1669_4 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (1600 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1669_5 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (2000 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_6 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (2400 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_7 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (2800 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_8 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (3200 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_9 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (3600 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_10 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (4000 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_11 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (4400 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_12 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (4800 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_13 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (5200 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_14 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (5600 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_15 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (6000 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000)) && decide (Q.Le 0 (pwQ e0DF1669 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_16 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (6400 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000)) && decide (Q.Le 0 (pwQ e0DF1669 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1669_17 : ∀ i, i < 400 → PL2 gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 (6800 + i) :=
  chkL2_ok gDF1669 (rr 99927617 72382) e0DF1669 1000000 LDF1669 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99927617 72382) 2000)) && decide (Q.Le 0 (pwQ e0DF1669 2000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 4000)) && decide (Q.Le 0 (pwQ e0DF1669 4000)) && decide (Q.Le 0 (pwQ (rr 99927617 72382) 6000)) && decide (Q.Le 0 (pwQ e0DF1669 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
