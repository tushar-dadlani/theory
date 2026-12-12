/-
  TDLean.Millennium.BSDCubeDerF1471b -- kernel checks `tUDF1471_0` … `lwFDF1471_2` of `BSDCubeDerF1471` (generated; see `BSDCubeDerF1471`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1471a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1471_0 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (0 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1471_1 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (400 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1471_2 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (800 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1471_3 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (1200 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1471_4 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (1600 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1471_5 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (2000 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_6 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (2400 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_7 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (2800 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_8 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (3200 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_9 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (3600 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_10 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (4000 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_11 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (4400 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_12 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (4800 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_13 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (5200 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_14 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (5600 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_15 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (6000 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_16 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (6400 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_17 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (6800 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_18 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (7200 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_19 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (7600 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_20 : ∀ i, i < 400 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (8000 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1471_21 : ∀ i, i < 7 → PU gDF1471 (rr 99917851 82148) 1000000 UDF1471 (8400 + i) :=
  chkU_ok gDF1471 (rr 99917851 82148) 1000000 UDF1471 7 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_0 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (0 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1471_1 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (400 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1471_2 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (800 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1471_3 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (1200 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1471_4 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (1600 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1471_5 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (2000 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_6 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (2400 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_7 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (2800 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_8 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (3200 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_9 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (3600 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_10 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (4000 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_11 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (4400 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_12 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (4800 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_13 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (5200 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_14 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (5600 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_15 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (6000 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_16 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (6400 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_17 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (6800 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_18 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (7200 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_19 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (7600 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_20 : ∀ i, i < 400 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (8000 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 8000)) && decide (Q.Le 0 (pwQ e0DF1471 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1471_21 : ∀ i, i < 7 → PL gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 (8400 + i) :=
  chkL_ok gDF1471 (rr 99917851 82148) e0DF1471 1000000 LDF1471 7 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99917851 82148) 2000)) && decide (Q.Le 0 (pwQ e0DF1471 2000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 4000)) && decide (Q.Le 0 (pwQ e0DF1471 4000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 6000)) && decide (Q.Le 0 (pwQ e0DF1471 6000)) && decide (Q.Le 0 (pwQ (rr 99917851 82148) 8000)) && decide (Q.Le 0 (pwQ e0DF1471 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1471_0 : ∀ m, m < 2000 → TbOKF (4 * (-14605927 : ℤ) + 1) trDF1471 stDF1471 pdDF1471 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1471_1 : ∀ i, i < 2000 → TbOKF (4 * (-14605927 : ℤ) + 1) trDF1471 stDF1471 pdDF1471 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1471_2 : ∀ i, i < 2000 → TbOKF (4 * (-14605927 : ℤ) + 1) trDF1471 stDF1471 pdDF1471 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1471_3 : ∀ i, i < 2000 → TbOKF (4 * (-14605927 : ℤ) + 1) trDF1471 stDF1471 pdDF1471 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1471_4 : ∀ i, i < 408 → TbOKF (4 * (-14605927 : ℤ) + 1) trDF1471 stDF1471 pdDF1471 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1471_0 : Q.Le XDF1471_0 (LwE gDF1471 UDF1471 LDF1471 ADF1471 250) := by unfold XDF1471_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_1 : Q.Le XDF1471_1 (LwS gDF1471 (UDF1471.drop 251) (LDF1471.drop 251) (ADF1471.drop 251) 251 250 XDF1471_0) := by
  unfold XDF1471_1 XDF1471_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1471_2 : Q.Le XDF1471_2 (LwS gDF1471 (UDF1471.drop 501) (LDF1471.drop 501) (ADF1471.drop 501) 501 250 XDF1471_1) := by
  unfold XDF1471_2 XDF1471_1; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
