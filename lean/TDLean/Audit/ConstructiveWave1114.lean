/-
  TDLean.Audit.ConstructiveWave1114 -- axiom guards for: the moment side of the local identity (qg_geo, qg_main); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftG

/-! ### W1114

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qg_ck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_ck

/-- info: 'TDLean.Constructive.Cx.qg_hint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_hint

/-- info: 'TDLean.Constructive.Cx.qg_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_term

/-- info: 'TDLean.Constructive.Cx.qg_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_sum

/-- info: 'TDLean.Constructive.Cx.qg_z3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_z3

/-- info: 'TDLean.Constructive.Cx.qg_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_geo

/-- info: 'TDLean.Constructive.Cx.qg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_alg

/-- info: 'TDLean.Constructive.Cx.qg_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_main
