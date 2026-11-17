/-
  TDLean.Audit.ConstructiveWave876 -- axiom guards for: a polynomial model of ξ on any disc (xi_modelW); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHModel

/-! ### W876

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_ofR_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR_mq

/-- info: 'TDLean.Constructive.Cx.norm_ofR_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR_inv

/-- info: 'TDLean.Constructive.Cx.bDB0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bDB0

/-- info: 'TDLean.Constructive.Cx.bDS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bDS0

/-- info: 'TDLean.Constructive.Cx.xm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xm_alg

/-- info: 'TDLean.Constructive.Cx.xm_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xm_q

/-- info: 'TDLean.Constructive.Cx.xm_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xm_err

/-- info: 'TDLean.Constructive.Cx.xi_modelW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_modelW
