/-
  TDLean.Millennium.BSDCubeDerF1709c -- kernel checks `tLDF1709_10` … `htbDF1709_1` of `BSDCubeDerF1709` (generated; see `BSDCubeDerF1709`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1709a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1709_10 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (4000 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_11 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (4400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_12 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (4800 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_13 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (5200 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_14 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (5600 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_15 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (6000 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_16 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (6400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_17 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (6800 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_18 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (7200 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_19 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (7600 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_20 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (8000 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_21 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (8400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_22 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (8800 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_23 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (9200 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_24 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (9600 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_25 : ∀ i, i < 400 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (10000 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 10000)) && decide (Q.Le 0 (pwQ e0DF1709 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1709_26 : ∀ i, i < 256 → PL2 gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 (10400 + i) :=
  chkL2_ok gDF1709 (rr 99929281 70718) e0DF1709 1000000 LDF1709 256 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99929281 70718) 2000)) && decide (Q.Le 0 (pwQ e0DF1709 2000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 4000)) && decide (Q.Le 0 (pwQ e0DF1709 4000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 6000)) && decide (Q.Le 0 (pwQ e0DF1709 6000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 8000)) && decide (Q.Le 0 (pwQ e0DF1709 8000)) && decide (Q.Le 0 (pwQ (rr 99929281 70718) 10000)) && decide (Q.Le 0 (pwQ e0DF1709 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1709_0 : ∀ m, m < 2000 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1709_1 : ∀ i, i < 2000 → TbOKF (4 * (-19714597 : ℤ) + 1) trDF1709 stDF1709 pdDF1709 (2000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
