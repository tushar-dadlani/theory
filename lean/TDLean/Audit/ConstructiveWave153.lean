/-
  TDLean.Audit.ConstructiveWave153 -- axiom guards for: Constructive ladder --
  the argument principle for rectangles: integrality, and no zeros gives no winding.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgPrin

/-- info: 'TDLean.Constructive.Cx.norm_hstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_hstep

/-- info: 'TDLean.Constructive.Cx.hp_derivI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_derivI

/-- info: 'TDLean.Constructive.Cx.vi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vi_alg

/-- info: 'TDLean.Constructive.Cx.vp_derivI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_derivI

/-- info: 'TDLean.Constructive.Cx.tele4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tele4

/-- info: 'TDLean.Constructive.Cx.cancel_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_apart

/-- info: 'TDLean.Constructive.Cx.vp_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_resp

/-- info: 'TDLean.Constructive.Cx.hp_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_resp

/-- info: 'TDLean.Constructive.Cx.ci_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ci_alg

/-- info: 'TDLean.Constructive.Cx.G_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_resp

/-- info: 'TDLean.Constructive.Cx.aside_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aside_h

/-- info: 'TDLean.Constructive.Cx.aside_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aside_v

/-- info: 'TDLean.Constructive.Cx.corner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.corner

/-- info: 'TDLean.Constructive.Cx.arg_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_int

/-- info: 'TDLean.Constructive.Cx.arg_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_zero
