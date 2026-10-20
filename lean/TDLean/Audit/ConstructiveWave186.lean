/-
  TDLean.Audit.ConstructiveWave186 -- axiom guards for: Constructive ladder --
  comparing the arguments of two paths

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgRatio

/-- info: 'TDLean.Constructive.Cx.log_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_chain

/-- info: 'TDLean.Constructive.Cx.ar1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ar1

/-- info: 'TDLean.Constructive.Cx.ar2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ar2

/-- info: 'TDLean.Constructive.Cx.ar3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ar3

/-- info: 'TDLean.Constructive.Cx.ar4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ar4

/-- info: 'TDLean.Constructive.Cx.ar5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ar5

/-- info: 'TDLean.Constructive.Cx.cancel_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_right

/-- info: 'TDLean.Constructive.Cx.exp_ratio_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ratio_one

/-- info: 'TDLean.Constructive.Cx.arg_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_ratio

/-- info: 'TDLean.Constructive.Cx.arg_ratio_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_ratio_im
