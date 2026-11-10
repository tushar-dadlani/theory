/-
  TDLean.Constructive.CxRS10000T0 -- **term checks `0`–`36` of the Riemann–Siegel certificate at `t = 20001/2`**, one kernel call each.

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

theorem rsTCxRS10000_0 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 0 ((rsCxRS10000).terms.getD 0 rst0) = true := by decide +kernel

theorem rsTCxRS10000_1 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 1 ((rsCxRS10000).terms.getD 1 rst0) = true := by decide +kernel

theorem rsTCxRS10000_2 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 2 ((rsCxRS10000).terms.getD 2 rst0) = true := by decide +kernel

theorem rsTCxRS10000_3 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 3 ((rsCxRS10000).terms.getD 3 rst0) = true := by decide +kernel

theorem rsTCxRS10000_4 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 4 ((rsCxRS10000).terms.getD 4 rst0) = true := by decide +kernel

theorem rsTCxRS10000_5 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 5 ((rsCxRS10000).terms.getD 5 rst0) = true := by decide +kernel

theorem rsTCxRS10000_6 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 6 ((rsCxRS10000).terms.getD 6 rst0) = true := by decide +kernel

theorem rsTCxRS10000_7 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 7 ((rsCxRS10000).terms.getD 7 rst0) = true := by decide +kernel

theorem rsTCxRS10000_8 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 8 ((rsCxRS10000).terms.getD 8 rst0) = true := by decide +kernel

theorem rsTCxRS10000_9 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 9 ((rsCxRS10000).terms.getD 9 rst0) = true := by decide +kernel

theorem rsTCxRS10000_10 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 10 ((rsCxRS10000).terms.getD 10 rst0) = true := by decide +kernel

theorem rsTCxRS10000_11 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 11 ((rsCxRS10000).terms.getD 11 rst0) = true := by decide +kernel

theorem rsTCxRS10000_12 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 12 ((rsCxRS10000).terms.getD 12 rst0) = true := by decide +kernel

theorem rsTCxRS10000_13 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 13 ((rsCxRS10000).terms.getD 13 rst0) = true := by decide +kernel

theorem rsTCxRS10000_14 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 14 ((rsCxRS10000).terms.getD 14 rst0) = true := by decide +kernel

theorem rsTCxRS10000_15 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 15 ((rsCxRS10000).terms.getD 15 rst0) = true := by decide +kernel

theorem rsTCxRS10000_16 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 16 ((rsCxRS10000).terms.getD 16 rst0) = true := by decide +kernel

theorem rsTCxRS10000_17 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 17 ((rsCxRS10000).terms.getD 17 rst0) = true := by decide +kernel

theorem rsTCxRS10000_18 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 18 ((rsCxRS10000).terms.getD 18 rst0) = true := by decide +kernel

theorem rsTCxRS10000_19 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 19 ((rsCxRS10000).terms.getD 19 rst0) = true := by decide +kernel

theorem rsTCxRS10000_20 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 20 ((rsCxRS10000).terms.getD 20 rst0) = true := by decide +kernel

theorem rsTCxRS10000_21 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 21 ((rsCxRS10000).terms.getD 21 rst0) = true := by decide +kernel

theorem rsTCxRS10000_22 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 22 ((rsCxRS10000).terms.getD 22 rst0) = true := by decide +kernel

theorem rsTCxRS10000_23 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 23 ((rsCxRS10000).terms.getD 23 rst0) = true := by decide +kernel

theorem rsTCxRS10000_24 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 24 ((rsCxRS10000).terms.getD 24 rst0) = true := by decide +kernel

theorem rsTCxRS10000_25 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 25 ((rsCxRS10000).terms.getD 25 rst0) = true := by decide +kernel

theorem rsTCxRS10000_26 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 26 ((rsCxRS10000).terms.getD 26 rst0) = true := by decide +kernel

theorem rsTCxRS10000_27 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 27 ((rsCxRS10000).terms.getD 27 rst0) = true := by decide +kernel

theorem rsTCxRS10000_28 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 28 ((rsCxRS10000).terms.getD 28 rst0) = true := by decide +kernel

theorem rsTCxRS10000_29 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 29 ((rsCxRS10000).terms.getD 29 rst0) = true := by decide +kernel

theorem rsTCxRS10000_30 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 30 ((rsCxRS10000).terms.getD 30 rst0) = true := by decide +kernel

theorem rsTCxRS10000_31 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 31 ((rsCxRS10000).terms.getD 31 rst0) = true := by decide +kernel

theorem rsTCxRS10000_32 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 32 ((rsCxRS10000).terms.getD 32 rst0) = true := by decide +kernel

theorem rsTCxRS10000_33 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 33 ((rsCxRS10000).terms.getD 33 rst0) = true := by decide +kernel

theorem rsTCxRS10000_34 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 34 ((rsCxRS10000).terms.getD 34 rst0) = true := by decide +kernel

theorem rsTCxRS10000_35 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 35 ((rsCxRS10000).terms.getD 35 rst0) = true := by decide +kernel

theorem rsTCxRS10000_36 : rsTermOK tCxRS10000 φCxRS10000 phCxRS10000 cICxRS10000 36 ((rsCxRS10000).terms.getD 36 rst0) = true := by decide +kernel

end Cx

end TDLean.Constructive
