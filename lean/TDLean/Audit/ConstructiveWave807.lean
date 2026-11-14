/-
  TDLean.Audit.ConstructiveWave807 -- axiom guards for: convexity in a hole from a hole certificate: models of xi, xi', xi'' from the polynomial model and Cauchy's estimate, and the check that gives convexity in the disc and so zeros on the line (no instance passes yet; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoleConvB

/-! ### W807

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pderQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pderQ

/-- info: 'TDLean.Constructive.Cx.pderQ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pderQ_spec

/-- info: 'TDLean.Constructive.Cx.lowPQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowPQ

/-- info: 'TDLean.Constructive.Cx.lowPQ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowPQ_spec

/-- info: 'TDLean.Constructive.Cx.hcR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcR

/-- info: 'TDLean.Constructive.Cx.cauchy_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_step

/-- info: 'TDLean.Constructive.Cx.HoleCert.model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.model

/-- info: 'TDLean.Constructive.Cx.HoleCert.ball1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.ball1

/-- info: 'TDLean.Constructive.Cx.hrho1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hrho1

/-- info: 'TDLean.Constructive.Cx.hrho2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hrho2

/-- info: 'TDLean.Constructive.Cx.HoleCert.dmodel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.dmodel

/-- info: 'TDLean.Constructive.Cx.q384_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q384_le

/-- info: 'TDLean.Constructive.Cx.HoleCert.ddmodel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.ddmodel

/-- info: 'TDLean.Constructive.Cx.e1Q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1Q

/-- info: 'TDLean.Constructive.Cx.holeConvChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holeConvChk

/-- info: 'TDLean.Constructive.Cx.lower_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lower_sub

/-- info: 'TDLean.Constructive.Cx.upper_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upper_add

/-- info: 'TDLean.Constructive.Cx.HoleCert.conv_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.conv_hole

/-- info: 'TDLean.Constructive.Cx.HoleCert.conv_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoleCert.conv_line
