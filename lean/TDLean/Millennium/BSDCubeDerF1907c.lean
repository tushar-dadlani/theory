/-
  TDLean.Millennium.BSDCubeDerF1907c -- kernel checks `tLDF1907_10` … `htbDF1907_1` of `BSDCubeDerF1907` (generated; see `BSDCubeDerF1907`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1907a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1907_10 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (4000 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_11 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (4400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_12 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (4800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_13 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (5200 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_14 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (5600 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_15 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (6000 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_16 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (6400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_17 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (6800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_18 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (7200 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_19 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (7600 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_20 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (8000 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_21 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (8400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_22 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (8800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_23 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (9200 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_24 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (9600 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_25 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (10000 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000)) && decide (Q.Le 0 (pwQ e0DF1907 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_26 : ∀ i, i < 400 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (10400 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000)) && decide (Q.Le 0 (pwQ e0DF1907 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1907_27 : ∀ i, i < 99 → PL2 gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 (10800 + i) :=
  chkL2_ok gDF1907 (rr 99936717 63282) e0DF1907 1000000 LDF1907 99 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99936717 63282) 2000)) && decide (Q.Le 0 (pwQ e0DF1907 2000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 4000)) && decide (Q.Le 0 (pwQ e0DF1907 4000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 6000)) && decide (Q.Le 0 (pwQ e0DF1907 6000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 8000)) && decide (Q.Le 0 (pwQ e0DF1907 8000)) && decide (Q.Le 0 (pwQ (rr 99936717 63282) 10000)) && decide (Q.Le 0 (pwQ e0DF1907 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1907_0 : ∀ m, m < 2000 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1907_1 : ∀ i, i < 2000 → TbOKF (4 * (-24547381 : ℤ) + 1) trDF1907 stDF1907 pdDF1907 (2000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
