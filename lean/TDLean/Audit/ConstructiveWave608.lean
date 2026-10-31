/-
  TDLean.Audit.ConstructiveWave608 -- axiom guards for: Integration by parts along a horizontal side (W608).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideIBP

/-! ### Integration by parts along a horizontal side (W608)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.integral_add_fn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_add_fn

/-- info: 'TDLean.Constructive.Cx.sideWs_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideWs_bd

/-- info: 'TDLean.Constructive.Cx.side_lin_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_lin_ucOn

/-- info: 'TDLean.Constructive.Cx.sideUs_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_respects

/-- info: 'TDLean.Constructive.Cx.side_ibp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_ibp

