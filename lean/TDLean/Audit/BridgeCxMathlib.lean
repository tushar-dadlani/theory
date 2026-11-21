/-
  TDLean.Audit.BridgeCxMathlib -- the Constructive tower's RH is Mathlib's `RiemannHypothesis`,
  by composing `BridgeCx.cx_rh_iff_zeta_rh` with `BridgeMathlibRH.zeta_rh_iff_mathlib`.
  A reformulation check; RH stays open. Classical (Audit only).
-/
import TDLean.Audit.BridgeCxRH
import TDLean.Audit.BridgeMathlibRH

namespace TDLean.Audit.BridgeCx

/-- **The tower's RH is Mathlib's RH.** -/
theorem cx_rh_iff_mathlib :
    TDLean.Constructive.Cx.RiemannHypothesis ↔ _root_.RiemannHypothesis :=
  cx_rh_iff_zeta_rh.trans TDLean.Audit.BridgeMathlibRH.zeta_rh_iff_mathlib

end TDLean.Audit.BridgeCx

/-- info: 'TDLean.Audit.BridgeCx.cx_rh_iff_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.cx_rh_iff_mathlib
