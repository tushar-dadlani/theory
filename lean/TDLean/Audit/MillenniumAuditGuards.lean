import TDLean.Audit.BridgeBSD800
import TDLean.Audit.BridgeBSD41Zero
import TDLean.Audit.BridgeBSDpRank
import TDLean.Audit.BridgeBSDnFinal
import TDLean.Audit.BridgeBSDp5Final
import TDLean.Millennium.QRChoiceFree
import TDLean.Constructive.CxEllProd

/-!
# Guards for cited theorems without their own guard (Millennium audit 2026-12, M6)

`docs/audit/millennium_2026-12.md` (M6) lists eight theorems cited in the README that are used by
guarded theorems but carry no `#print axioms` guard of their own. This file pins each one:
six in `Audit/` (classical tier, `[propext, Classical.choice, Quot.sound]`) and two choice-free
ones (`[propext, Quot.sound]`).
-/

/-- info: 'TDLean.Audit.BridgeBSD800.L_analyticOnNhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD800.L_analyticOnNhd

/-- info: 'TDLean.Audit.BridgeBSD41.tendsto_toC_HInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.tendsto_toC_HInt

/-- info: 'TDLean.Audit.BridgeBSDpRank.Wp_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDpRank.Wp_minimal

/-- info: 'TDLean.Audit.BridgeBSDnFinal.mem_pairsLt1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnFinal.mem_pairsLt1000

/-- info: 'TDLean.Audit.BridgeBSDp5.rank_Ep5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.rank_Ep5

/-- info: 'TDLean.Audit.BridgeBSDp5.BSD_E13_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDp5.BSD_E13_of_deriv

/-- info: 'TDLean.Millennium.BSD.QRCF.leg_gauss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.QRCF.leg_gauss

/-- info: 'TDLean.Constructive.Cx.ell_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_prod
