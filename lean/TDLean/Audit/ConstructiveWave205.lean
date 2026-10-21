/-
  TDLean.Audit.ConstructiveWave205 -- axiom guards for: Constructive ladder --
  exp remainder of any order

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExpRemK

/-- info: 'TDLean.Constructive.Cx.tm_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_anti

/-- info: 'TDLean.Constructive.Cx.tm_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_le_one

/-- info: 'TDLean.Constructive.Cx.sub_top_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_top_alg

/-- info: 'TDLean.Constructive.Cx.psumN_remK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_remK

/-- info: 'TDLean.Constructive.Cx.exp_remK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_remK
