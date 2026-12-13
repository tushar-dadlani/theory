/-
  TDLean.Millennium.BSDCubeDerF1831c -- kernel checks `tLDF1831_10` … `htbDF1831_1` of `BSDCubeDerF1831` (generated; see `BSDCubeDerF1831`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1831a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1831_10 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (4000 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 4000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_11 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (4400 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 4400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_12 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (4800 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 4800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_13 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (5200 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 5200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_14 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (5600 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 5600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_15 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (6000 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 6000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_16 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (6400 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 6400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_17 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (6800 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 6800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_18 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (7200 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 7200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_19 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (7600 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 7600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_20 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (8000 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 8000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_21 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (8400 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 8400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_22 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (8800 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 8800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_23 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (9200 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 9200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_24 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (9600 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_25 : ∀ i, i < 400 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (10000 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 10000)) && decide (Q.Le 0 (pwQ e0DF1831 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1831_26 : ∀ i, i < 65 → PL2 gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 (10400 + i) :=
  chkL2_ok gDF1831 (rr 99934054 65945) e0DF1831 1000000 LDF1831 65 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99934054 65945) 2000)) && decide (Q.Le 0 (pwQ e0DF1831 2000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 4000)) && decide (Q.Le 0 (pwQ e0DF1831 4000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 6000)) && decide (Q.Le 0 (pwQ e0DF1831 6000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 8000)) && decide (Q.Le 0 (pwQ e0DF1831 8000)) && decide (Q.Le 0 (pwQ (rr 99934054 65945) 10000)) && decide (Q.Le 0 (pwQ e0DF1831 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1831_0 : ∀ m, m < 2000 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1831_1 : ∀ i, i < 2000 → TbOKF (4 * (-22629787 : ℤ) + 1) trDF1831 stDF1831 pdDF1831 (2000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
