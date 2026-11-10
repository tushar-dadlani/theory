/-
  TDLean.Constructive.CxRS10000T0a -- **term checks `37`–`38` of the Riemann–Siegel certificate at `t = 20001/2`**.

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

theorem rsTCxRS10000_37 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 37 ((rsCxRS10000).terms.getD 37 rst0) = true := by decide +kernel

theorem rsTCxRS10000_38 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) = true := by decide +kernel

end Cx

end TDLean.Constructive
