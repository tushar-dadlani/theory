/-
  TDLean.Audit.ConstructiveWave261 -- axiom guards for: Constructive ladder --
  exact zeros of zeta on the critical line from a sign change of Z, given local non-vanishing

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLineZero

/-- info: 'TDLean.Constructive.Cx.q_half_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_half_inv

/-- info: 'TDLean.Constructive.Cx.q_sq_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sq_half

/-- info: 'TDLean.Constructive.Cx.le_zero_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_zero_of_sq

/-- info: 'TDLean.Constructive.Cx.eqv_zero_of_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_zero_of_normSq

/-- info: 'TDLean.Constructive.Cx.zeta_of_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_of_xi

/-- info: 'TDLean.Constructive.Cx.zInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zInv

/-- info: 'TDLean.Constructive.Cx.zInv'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zInv'

/-- info: 'TDLean.Constructive.Cx.zZero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zZero

/-- info: 'TDLean.Constructive.Cx.zeta_line_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_zero

/-- info: 'TDLean.Constructive.Cx.eqv0_of_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv0_of_neg

/-- info: 'TDLean.Constructive.Cx.zZero'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zZero'

/-- info: 'TDLean.Constructive.Cx.zeta_line_zero'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_zero'
