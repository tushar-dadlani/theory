/-
  TDLean.Constructive.CxRS10000T39p -- **the other conjuncts of the check of term `39`** of the Riemann–Siegel certificate at `t = 20001/2`, one kernel call each.

  Split out of `CxRS10000` so that no Lean process needs more than about 5 GB of resident memory (the single
  module of 374 kernel calls reached 8 GB). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRS10000D

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rsT39A : expBoxOK (ivNegR (lamRe φCxRS10000 39)) (lamIm φCxRS10000 39) rsdCxRS10000_39.kE = true := by decide +kernel

theorem rsT39B : decide (rsdCxRS10000_39.K ≤ segCount rsdCxRS10000_39 * rsdCxRS10000_39.L) = true := by decide +kernel

theorem rsT39C : dkSub (rsInit φCxRS10000 39 rsdCxRS10000_39) (rsdCxRS10000_39.cps.getD 0 dk0) = true := by decide +kernel

theorem rsT39D : lnatOK 39 rsdCxRS10000_39.l1 rsdCxRS10000_39.l2 = true := by decide +kernel

theorem rsT39E : expBoxOK (mReI tCxRS10000 φCxRS10000 phCxRS10000 (rsdCxRS10000_39.l1, rsdCxRS10000_39.l2)) (if rsdCxRS10000_39.negM then ivNegR (mImI tCxRS10000 φCxRS10000 phCxRS10000 (rsdCxRS10000_39.l1, rsdCxRS10000_39.l2)) else mImI tCxRS10000 φCxRS10000 phCxRS10000 (rsdCxRS10000_39.l1, rsdCxRS10000_39.l2)) rsdCxRS10000_39.kM = true := by decide +kernel

theorem rsT39F : decide (1 ≤ rsdCxRS10000_39.K) = true := by decide +kernel

theorem rsT39H : zbSub (rsTermBox tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 39 rsdCxRS10000_39) rsdCxRS10000_39.box = true := by decide +kernel

end Cx

end TDLean.Constructive
