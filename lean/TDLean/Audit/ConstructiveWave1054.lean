/-
  TDLean.Audit.ConstructiveWave1054 -- axiom guards for: the pole contribution of the Li weight is −2πi·λ_n, unconditionally (lb_res); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiBox

/-! ### W1054

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lbC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lbC

/-- info: 'TDLean.Constructive.Cx.lbK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lbK

/-- info: 'TDLean.Constructive.Cx.lbW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lbW

/-- info: 'TDLean.Constructive.Cx.lb_ucs_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_ucs_sum

/-- info: 'TDLean.Constructive.Cx.lb_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_lin

/-- info: 'TDLean.Constructive.Cx.lb_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_alg

/-- info: 'TDLean.Constructive.Cx.lb_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_coef

/-- info: 'TDLean.Constructive.Cx.lb_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_sum

/-- info: 'TDLean.Constructive.Cx.lb_T_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_T_ucs

/-- info: 'TDLean.Constructive.Cx.lb_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_res
