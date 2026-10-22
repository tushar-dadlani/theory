/-
  TDLean.Audit.ConstructiveWave278 -- axiom guards for: Constructive ladder --
  quadratic remainder of a theta term

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaQuad

/-- info: 'TDLean.Constructive.Cx.exp_rem1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem1

/-- info: 'TDLean.Constructive.Cx.exp_rem0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem0

/-- info: 'TDLean.Constructive.Cx.rexp_rem1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_rem1

/-- info: 'TDLean.Constructive.Cx.rexp_rem0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_rem0

/-- info: 'TDLean.Constructive.Cx.th_rem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_rem_alg

/-- info: 'TDLean.Constructive.Cx.delta_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delta_eqv

/-- info: 'TDLean.Constructive.Cx.ofR_sub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_sub1

/-- info: 'TDLean.Constructive.Cx.ofR_sub0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_sub0

/-- info: 'TDLean.Constructive.Cx.sq_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_le_of

/-- info: 'TDLean.Constructive.Cx.quad_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_rem
