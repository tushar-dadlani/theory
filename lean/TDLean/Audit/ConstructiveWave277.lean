/-
  TDLean.Audit.ConstructiveWave277 -- axiom guards for: Constructive ladder --
  midpoint rule with quadratic-remainder error

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMidpoint

/-- info: 'TDLean.Constructive.Cx.uci_xm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_xm

/-- info: 'TDLean.Constructive.Cx.quad_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_alg

/-- info: 'TDLean.Constructive.Cx.quadG_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quadG_deriv

/-- info: 'TDLean.Constructive.Cx.intI_lin_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_lin_zero

/-- info: 'TDLean.Constructive.Cx.sub2_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub2_eqv

/-- info: 'TDLean.Constructive.Cx.zero2_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero2_eqv

/-- info: 'TDLean.Constructive.Cx.neg0_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg0_eqv

/-- info: 'TDLean.Constructive.Cx.midpt_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.midpt_alg

/-- info: 'TDLean.Constructive.Cx.midpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.midpt
