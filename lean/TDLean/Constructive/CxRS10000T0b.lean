/-
  TDLean.Constructive.CxRS10000T0b -- **term check `39` of the Riemann–Siegel certificate at `t = 20001/2`** (the longest chain), assembled from `CxRS10000T39p` and the inverse ranges `CxRS10000T39i0`–`i6` (one kernel call for the whole term needed over 8 GB).

  Split out of `CxRS10000` so that no Lean process needs more than about 5 GB of resident memory (the single
  module of 374 kernel calls reached 8 GB). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRS10000T39p
import TDLean.Constructive.CxRS10000T39i0
import TDLean.Constructive.CxRS10000T39i1
import TDLean.Constructive.CxRS10000T39i2
import TDLean.Constructive.CxRS10000T39i3
import TDLean.Constructive.CxRS10000T39i4
import TDLean.Constructive.CxRS10000T39i5
import TDLean.Constructive.CxRS10000T39i6

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem rsT39invs : invsOK tCxRS10000 rsdCxRS10000_39.iw rsdCxRS10000_39.K = true := by
  have h1 : invsOK tCxRS10000 rsdCxRS10000_39.iw 800 = true := by
    rw [show (800 : Nat) = 400 + 400 from rfl, invsOK_add, rsT39inv0, rsT39inv1]; rfl
  have h2 : invsOK tCxRS10000 rsdCxRS10000_39.iw 1100 = true := by
    rw [show (1100 : Nat) = 800 + 300 from rfl, invsOK_add, h1, rsT39inv2]; rfl
  have h3 : invsOK tCxRS10000 rsdCxRS10000_39.iw 1300 = true := by
    rw [show (1300 : Nat) = 1100 + 200 from rfl, invsOK_add, h2, rsT39inv3]; rfl
  have h4 : invsOK tCxRS10000 rsdCxRS10000_39.iw 1480 = true := by
    rw [show (1480 : Nat) = 1300 + 180 from rfl, invsOK_add, h3, rsT39inv5]; rfl
  have h5 : invsOK tCxRS10000 rsdCxRS10000_39.iw 1600 = true := by
    rw [show (1600 : Nat) = 1480 + 120 from rfl, invsOK_add, h4, rsT39inv6]; rfl
  rw [show rsdCxRS10000_39.K = 1600 + 137 from rfl, invsOK_add, h5, rsT39inv4]; rfl

theorem rsTCxRS10000_39 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 39 ((rsCxRS10000).terms.getD 39 rst0) = true := by
  have e : (rsCxRS10000).terms.getD 39 rst0 = rsdCxRS10000_39 := rfl
  have hk : rsdCxRS10000_39.kum = true := rfl
  rw [e]; unfold rsTermOK
  rw [rsT39A, rsT39B, rsT39C, if_pos hk, rsT39D, rsT39E, rsT39F, rsT39invs, rsT39H]; rfl

end Cx

end TDLean.Constructive
