/-
  TDLean.Audit.ConstructiveWave434 -- axiom guards for: W434 data pigeonhole.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPigData

/-! ### W434 data pigeonhole

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fnotFrom_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fnotFrom_spec

/-- info: 'TDLean.Constructive.Cx.firstNot_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.firstNot_spec

/-- info: 'TDLean.Constructive.Cx.dpig_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpig_spec

