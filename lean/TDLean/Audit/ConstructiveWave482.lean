/-
  TDLean.Audit.ConstructiveWave482 -- axiom guards for: Selberg A5b: pointwise bounds for F_S on the Perron line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLem13
import TDLean.Constructive.CxLem13A
import TDLean.Constructive.CxLem13U

/-! ### Selberg A5b: pointwise bounds for F_S on the Perron line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.U_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.U_near

/-- info: 'TDLean.Constructive.Cx.alSer_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alSer_sq_le

/-- info: 'TDLean.Constructive.Cx.alS_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alS_hasDeriv

/-- info: 'TDLean.Constructive.Cx.uci_alLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_alLine

/-- info: 'TDLean.Constructive.Cx.F_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_near

/-- info: 'TDLean.Constructive.Cx.F_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_far

/-- info: 'TDLean.Constructive.Cx.u_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.u_norm

