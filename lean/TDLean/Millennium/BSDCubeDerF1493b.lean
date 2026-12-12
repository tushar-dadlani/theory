/-
  TDLean.Millennium.BSDCubeDerF1493b -- kernel checks `tUDF1493_0` … `lwFDF1493_2` of `BSDCubeDerF1493` (generated; see `BSDCubeDerF1493`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1493a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1493_0 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (0 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1493_1 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (400 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1493_2 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (800 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1493_3 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (1200 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1493_4 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (1600 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1493_5 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (2000 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_6 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (2400 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_7 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (2800 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_8 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (3200 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_9 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (3600 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_10 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (4000 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_11 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (4400 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_12 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (4800 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_13 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (5200 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_14 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (5600 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_15 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (6000 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_16 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (6400 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_17 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (6800 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_18 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (7200 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_19 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (7600 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_20 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (8000 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_21 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (8400 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_22 : ∀ i, i < 400 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (8800 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1493_23 : ∀ i, i < 109 → PU gDF1493 (rr 99919072 80927) 1000000 UDF1493 (9200 + i) :=
  chkU_ok gDF1493 (rr 99919072 80927) 1000000 UDF1493 109 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_0 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (0 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1493_1 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (400 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1493_2 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (800 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1493_3 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (1200 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1493_4 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (1600 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1493_5 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (2000 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_6 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (2400 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_7 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (2800 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_8 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (3200 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_9 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (3600 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_10 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (4000 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_11 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (4400 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_12 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (4800 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_13 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (5200 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_14 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (5600 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_15 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (6000 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_16 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (6400 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_17 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (6800 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_18 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (7200 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_19 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (7600 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_20 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (8000 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000)) && decide (Q.Le 0 (pwQ e0DF1493 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_21 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (8400 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000)) && decide (Q.Le 0 (pwQ e0DF1493 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_22 : ∀ i, i < 400 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (8800 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000)) && decide (Q.Le 0 (pwQ e0DF1493 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1493_23 : ∀ i, i < 109 → PL gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 (9200 + i) :=
  chkL_ok gDF1493 (rr 99919072 80927) e0DF1493 1000000 LDF1493 109 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99919072 80927) 2000)) && decide (Q.Le 0 (pwQ e0DF1493 2000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 4000)) && decide (Q.Le 0 (pwQ e0DF1493 4000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 6000)) && decide (Q.Le 0 (pwQ e0DF1493 6000)) && decide (Q.Le 0 (pwQ (rr 99919072 80927) 8000)) && decide (Q.Le 0 (pwQ e0DF1493 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1493_0 : ∀ m, m < 2000 → TbOKF (4 * (-15046081 : ℤ) + 1) trDF1493 stDF1493 pdDF1493 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1493_1 : ∀ i, i < 2000 → TbOKF (4 * (-15046081 : ℤ) + 1) trDF1493 stDF1493 pdDF1493 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1493_2 : ∀ i, i < 2000 → TbOKF (4 * (-15046081 : ℤ) + 1) trDF1493 stDF1493 pdDF1493 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1493_3 : ∀ i, i < 2000 → TbOKF (4 * (-15046081 : ℤ) + 1) trDF1493 stDF1493 pdDF1493 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1493_4 : ∀ i, i < 1310 → TbOKF (4 * (-15046081 : ℤ) + 1) trDF1493 stDF1493 pdDF1493 (8000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem lwDF1493_0 : Q.Le XDF1493_0 (LwE gDF1493 UDF1493 LDF1493 ADF1493 250) := by unfold XDF1493_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_1 : Q.Le XDF1493_1 (LwS gDF1493 (UDF1493.drop 251) (LDF1493.drop 251) (ADF1493.drop 251) 251 250 XDF1493_0) := by
  unfold XDF1493_1 XDF1493_0; decide +kernel

set_option maxRecDepth 100000 in
theorem lwFDF1493_2 : Q.Le XDF1493_2 (LwS gDF1493 (UDF1493.drop 501) (LDF1493.drop 501) (ADF1493.drop 501) 501 250 XDF1493_1) := by
  unfold XDF1493_2 XDF1493_1; decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
