/-
  TDLean.Millennium.BSDCubeDerF1987b -- kernel checks `tUDF1987_0` … `tLDF1987_17` of `BSDCubeDerF1987` (generated; see `BSDCubeDerF1987`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1987a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tUDF1987_0 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (0 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1987_1 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (400 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1987_2 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (800 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1987_3 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (1200 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1987_4 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (1600 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tUDF1987_5 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (2000 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_6 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (2400 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_7 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (2800 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_8 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (3200 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_9 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (3600 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_10 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (4000 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_11 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (4400 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_12 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (4800 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_13 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (5200 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_14 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (5600 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_15 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (6000 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_16 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (6400 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_17 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (6800 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_18 : ∀ i, i < 400 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (7200 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tUDF1987_19 : ∀ i, i < 149 → PU2 gDF1987 (rr 99894772 105227) 1000000 UDF1987 (7600 + i) :=
  chkU2_ok gDF1987 (rr 99894772 105227) 1000000 UDF1987 149 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_0 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (0 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 0 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1987_1 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (400 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 400 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1987_2 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (800 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 800 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1987_3 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (1200 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 1200 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1987_4 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (1600 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 1600 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tLDF1987_5 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (2000 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 2000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_6 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (2400 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 2400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_7 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (2800 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 2800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_8 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (3200 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 3200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_9 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (3600 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 3600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_10 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (4000 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_11 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (4400 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_12 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (4800 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_13 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (5200 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_14 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (5600 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_15 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (6000 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000)) && decide (Q.Le 0 (pwQ e0DF1987 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_16 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (6400 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000)) && decide (Q.Le 0 (pwQ e0DF1987 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1987_17 : ∀ i, i < 400 → PL2 gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 (6800 + i) :=
  chkL2_ok gDF1987 (rr 99894772 105227) e0DF1987 1000000 LDF1987 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99894772 105227) 2000)) && decide (Q.Le 0 (pwQ e0DF1987 2000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 4000)) && decide (Q.Le 0 (pwQ e0DF1987 4000)) && decide (Q.Le 0 (pwQ (rr 99894772 105227) 6000)) && decide (Q.Le 0 (pwQ e0DF1987 6000))) (by decide +kernel))

end TDLean.Millennium.BSD.SX.CS.AD
