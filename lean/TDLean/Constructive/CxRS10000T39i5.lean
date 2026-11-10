/-
  TDLean.Constructive.CxRS10000T39i5 -- **inverse checks `1300`–`1479` of term `39`** of the Riemann–Siegel certificate at `t = 20001/2`, one kernel call.

  Split out of `CxRS10000` so that no Lean process needs more than about 5 GB of resident memory (the single
  module of 374 kernel calls reached 8 GB). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRS10000T39

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rsT39inv5 : invsR tCxRS10000 rsdCxRS10000_39.iw 1300 180 = true := by decide +kernel

end Cx

end TDLean.Constructive
