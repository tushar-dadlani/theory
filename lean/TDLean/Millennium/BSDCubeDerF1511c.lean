/-
  TDLean.Millennium.BSDCubeDerF1511c -- kernel checks `tLDF1511_11` … `htbDF1511_1` of `BSDCubeDerF1511` (generated; see `BSDCubeDerF1511`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1511a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1511_11 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (4400 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_12 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (4800 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_13 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (5200 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_14 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (5600 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_15 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (6000 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_16 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (6400 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_17 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (6800 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_18 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (7200 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_19 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (7600 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_20 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (8000 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 8000)) && decide (Q.Le 0 (pwQ e0DF1511 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_21 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (8400 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 8000)) && decide (Q.Le 0 (pwQ e0DF1511 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_22 : ∀ i, i < 400 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (8800 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 8000)) && decide (Q.Le 0 (pwQ e0DF1511 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1511_23 : ∀ i, i < 221 → PL2 gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 (9200 + i) :=
  chkL2_ok gDF1511 (rr 99920070 79929) e0DF1511 1000000 LDF1511 221 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99920070 79929) 2000)) && decide (Q.Le 0 (pwQ e0DF1511 2000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 4000)) && decide (Q.Le 0 (pwQ e0DF1511 4000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 6000)) && decide (Q.Le 0 (pwQ e0DF1511 6000)) && decide (Q.Le 0 (pwQ (rr 99920070 79929) 8000)) && decide (Q.Le 0 (pwQ e0DF1511 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1511_0 : ∀ m, m < 2000 → TbOKF (4 * (-15411067 : ℤ) + 1) trDF1511 stDF1511 pdDF1511 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1511_1 : ∀ i, i < 2000 → TbOKF (4 * (-15411067 : ℤ) + 1) trDF1511 stDF1511 pdDF1511 (2000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
