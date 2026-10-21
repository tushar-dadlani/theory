/-
  TDLean.Audit.ConstructiveWave232 -- axiom guards for: Constructive ladder --
  zeta lower bound with the sample bound at cut-off S

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaBelow

/-- info: 'TDLean.Constructive.Cx.le_add_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_sub

/-- info: 'TDLean.Constructive.Cx.sub_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_le_norm

/-- info: 'TDLean.Constructive.Cx.nsub_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsub_comm

/-- info: 'TDLean.Constructive.Cx.zeta_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_below
