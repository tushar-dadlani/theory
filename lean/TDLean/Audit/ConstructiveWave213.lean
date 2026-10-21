/-
  TDLean.Audit.ConstructiveWave213 -- axiom guards for: Constructive ladder --
  exp remainder with the factorial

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

/-- info: 'TDLean.Constructive.Cx.tm_add_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_add_le

/-- info: 'TDLean.Constructive.Cx.psumN_remKs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_remKs

/-- info: 'TDLean.Constructive.Cx.exp_remKs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_remKs
