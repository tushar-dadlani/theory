/-
  TDLean.Constructive.CxRS10000S0 -- **segment checks 51 of the `201` of the Riemann–Siegel certificate at `t = 20001/2`**, one kernel call each.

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

theorem rsSCxRS10000_0_0 : rsSegOK tCxRS10000 φCxRS10000 0 ((rsCxRS10000).terms.getD 0 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_1_0 : rsSegOK tCxRS10000 φCxRS10000 1 ((rsCxRS10000).terms.getD 1 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_2_0 : rsSegOK tCxRS10000 φCxRS10000 2 ((rsCxRS10000).terms.getD 2 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_3_0 : rsSegOK tCxRS10000 φCxRS10000 3 ((rsCxRS10000).terms.getD 3 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_4_0 : rsSegOK tCxRS10000 φCxRS10000 4 ((rsCxRS10000).terms.getD 4 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_5_0 : rsSegOK tCxRS10000 φCxRS10000 5 ((rsCxRS10000).terms.getD 5 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_6_0 : rsSegOK tCxRS10000 φCxRS10000 6 ((rsCxRS10000).terms.getD 6 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_7_0 : rsSegOK tCxRS10000 φCxRS10000 7 ((rsCxRS10000).terms.getD 7 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_8_0 : rsSegOK tCxRS10000 φCxRS10000 8 ((rsCxRS10000).terms.getD 8 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_9_0 : rsSegOK tCxRS10000 φCxRS10000 9 ((rsCxRS10000).terms.getD 9 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_10_0 : rsSegOK tCxRS10000 φCxRS10000 10 ((rsCxRS10000).terms.getD 10 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_11_0 : rsSegOK tCxRS10000 φCxRS10000 11 ((rsCxRS10000).terms.getD 11 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_12_0 : rsSegOK tCxRS10000 φCxRS10000 12 ((rsCxRS10000).terms.getD 12 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_13_0 : rsSegOK tCxRS10000 φCxRS10000 13 ((rsCxRS10000).terms.getD 13 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_14_0 : rsSegOK tCxRS10000 φCxRS10000 14 ((rsCxRS10000).terms.getD 14 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_15_0 : rsSegOK tCxRS10000 φCxRS10000 15 ((rsCxRS10000).terms.getD 15 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_16_0 : rsSegOK tCxRS10000 φCxRS10000 16 ((rsCxRS10000).terms.getD 16 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_17_0 : rsSegOK tCxRS10000 φCxRS10000 17 ((rsCxRS10000).terms.getD 17 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_18_0 : rsSegOK tCxRS10000 φCxRS10000 18 ((rsCxRS10000).terms.getD 18 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_19_0 : rsSegOK tCxRS10000 φCxRS10000 19 ((rsCxRS10000).terms.getD 19 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_20_0 : rsSegOK tCxRS10000 φCxRS10000 20 ((rsCxRS10000).terms.getD 20 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_21_0 : rsSegOK tCxRS10000 φCxRS10000 21 ((rsCxRS10000).terms.getD 21 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_22_0 : rsSegOK tCxRS10000 φCxRS10000 22 ((rsCxRS10000).terms.getD 22 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_23_0 : rsSegOK tCxRS10000 φCxRS10000 23 ((rsCxRS10000).terms.getD 23 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_24_0 : rsSegOK tCxRS10000 φCxRS10000 24 ((rsCxRS10000).terms.getD 24 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_25_0 : rsSegOK tCxRS10000 φCxRS10000 25 ((rsCxRS10000).terms.getD 25 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_26_0 : rsSegOK tCxRS10000 φCxRS10000 26 ((rsCxRS10000).terms.getD 26 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_27_0 : rsSegOK tCxRS10000 φCxRS10000 27 ((rsCxRS10000).terms.getD 27 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_28_0 : rsSegOK tCxRS10000 φCxRS10000 28 ((rsCxRS10000).terms.getD 28 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_29_0 : rsSegOK tCxRS10000 φCxRS10000 29 ((rsCxRS10000).terms.getD 29 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_30_0 : rsSegOK tCxRS10000 φCxRS10000 30 ((rsCxRS10000).terms.getD 30 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_31_0 : rsSegOK tCxRS10000 φCxRS10000 31 ((rsCxRS10000).terms.getD 31 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_32_0 : rsSegOK tCxRS10000 φCxRS10000 32 ((rsCxRS10000).terms.getD 32 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_33_0 : rsSegOK tCxRS10000 φCxRS10000 33 ((rsCxRS10000).terms.getD 33 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_34_0 : rsSegOK tCxRS10000 φCxRS10000 34 ((rsCxRS10000).terms.getD 34 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_35_0 : rsSegOK tCxRS10000 φCxRS10000 35 ((rsCxRS10000).terms.getD 35 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_35_1 : rsSegOK tCxRS10000 φCxRS10000 35 ((rsCxRS10000).terms.getD 35 rst0) 1 = true := by decide +kernel

theorem rsSCxRS10000_36_0 : rsSegOK tCxRS10000 φCxRS10000 36 ((rsCxRS10000).terms.getD 36 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_36_1 : rsSegOK tCxRS10000 φCxRS10000 36 ((rsCxRS10000).terms.getD 36 rst0) 1 = true := by decide +kernel

theorem rsSCxRS10000_37_0 : rsSegOK tCxRS10000 φCxRS10000 37 ((rsCxRS10000).terms.getD 37 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_37_1 : rsSegOK tCxRS10000 φCxRS10000 37 ((rsCxRS10000).terms.getD 37 rst0) 1 = true := by decide +kernel

theorem rsSCxRS10000_37_2 : rsSegOK tCxRS10000 φCxRS10000 37 ((rsCxRS10000).terms.getD 37 rst0) 2 = true := by decide +kernel

theorem rsSCxRS10000_38_0 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_38_1 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 1 = true := by decide +kernel

theorem rsSCxRS10000_38_2 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 2 = true := by decide +kernel

theorem rsSCxRS10000_38_3 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 3 = true := by decide +kernel

theorem rsSCxRS10000_38_4 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 4 = true := by decide +kernel

theorem rsSCxRS10000_38_5 : rsSegOK tCxRS10000 φCxRS10000 38 ((rsCxRS10000).terms.getD 38 rst0) 5 = true := by decide +kernel

theorem rsSCxRS10000_39_0 : rsSegOK tCxRS10000 φCxRS10000 39 ((rsCxRS10000).terms.getD 39 rst0) 0 = true := by decide +kernel

theorem rsSCxRS10000_39_1 : rsSegOK tCxRS10000 φCxRS10000 39 ((rsCxRS10000).terms.getD 39 rst0) 1 = true := by decide +kernel

theorem rsSCxRS10000_39_2 : rsSegOK tCxRS10000 φCxRS10000 39 ((rsCxRS10000).terms.getD 39 rst0) 2 = true := by decide +kernel

end Cx

end TDLean.Constructive
