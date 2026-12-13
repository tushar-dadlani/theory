/-
  TDLean.Millennium.BSDCubeDerF1583b -- kernel checks `tUDF1583_0` … `tLDF1583_19` of `BSDCubeDerF1583` (generated; see `BSDCubeDerF1583`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1583a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1583_0 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (0 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1583_1 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (400 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1583_2 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (800 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1583_3 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (1200 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1583_4 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (1600 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1583_5 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (2000 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_6 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (2400 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_7 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (2800 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_8 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (3200 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_9 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (3600 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_10 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (4000 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_11 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (4400 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_12 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (4800 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_13 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (5200 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_14 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (5600 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_15 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (6000 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_16 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (6400 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_17 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (6800 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_18 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (7200 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_19 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (7600 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_20 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (8000 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_21 : ∀ i, i < 400 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (8400 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1583_22 : ∀ i, i < 248 → PU2 gDF1583 (rr 99923732 76267) 1000000 UDF1583 (8800 + i) :=
  chkU2_ok gDF1583 (rr 99923732 76267) 1000000 UDF1583 248 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_0 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (0 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1583_1 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (400 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1583_2 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (800 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1583_3 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (1200 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1583_4 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (1600 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1583_5 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (2000 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_6 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (2400 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_7 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (2800 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_8 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (3200 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_9 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (3600 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_10 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (4000 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_11 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (4400 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_12 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (4800 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_13 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (5200 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_14 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (5600 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_15 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (6000 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_16 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (6400 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_17 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (6800 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_18 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (7200 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1583_19 : ∀ i, i < 400 → PL2 gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 (7600 + i) :=
  chkL2_ok gDF1583 (rr 99923732 76267) e0DF1583 1000000 LDF1583 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99923732 76267) 2000)) && decide (Q.Le 0 (pwQ e0DF1583 2000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 4000)) && decide (Q.Le 0 (pwQ e0DF1583 4000)) && decide (Q.Le 0 (pwQ (rr 99923732 76267) 6000)) && decide (Q.Le 0 (pwQ e0DF1583 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
