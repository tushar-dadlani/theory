/-
  TDLean.Millennium.BSDCubeDerF1993d -- kernel checks `tLDF1993_24` … `htbDF1993_4` of `BSDCubeDerF1993` (generated; see `BSDCubeDerF1993`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerF1993a

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false
-- elaborate the kernel checks one at a time (parallel elaboration multiplies their peak memory)
set_option Elab.async false

set_option maxRecDepth 100000 in
theorem tLDF1993_24 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (9600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 9600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_25 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (10000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 10000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_26 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (10400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 10400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_27 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (10800 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 10800 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_28 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (11200 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 11200 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_29 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (11600 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 11600 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_30 : ∀ i, i < 400 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (12000 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 400 12000 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 12000)) && decide (Q.Le 0 (pwQ e0DF1993 12000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem tLDF1993_31 : ∀ i, i < 27 → PL2 gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 (12400 + i) :=
  chkL2_ok gDF1993 (rr 99939381 60618) e0DF1993 1000000 LDF1993 27 12400 (stage_ok (a := decide (Q.Le 0 (pwQ (rr 99939381 60618) 2000)) && decide (Q.Le 0 (pwQ e0DF1993 2000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 4000)) && decide (Q.Le 0 (pwQ e0DF1993 4000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 6000)) && decide (Q.Le 0 (pwQ e0DF1993 6000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 8000)) && decide (Q.Le 0 (pwQ e0DF1993 8000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 10000)) && decide (Q.Le 0 (pwQ e0DF1993 10000)) && decide (Q.Le 0 (pwQ (rr 99939381 60618) 12000)) && decide (Q.Le 0 (pwQ e0DF1993 12000))) (by decide +kernel))

set_option maxRecDepth 100000 in
theorem htbDF1993_0 : ∀ m, m < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 m := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1993_1 : ∀ i, i < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (2000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1993_2 : ∀ i, i < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (4000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1993_3 : ∀ i, i < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (6000 + i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem htbDF1993_4 : ∀ i, i < 2000 → TbOKF (4 * (-26811331 : ℤ) + 1) trDF1993 stDF1993 pdDF1993 (8000 + i) := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD
