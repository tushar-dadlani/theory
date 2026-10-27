/-
  TDLean.Audit.ConstructiveWave564 -- axiom guards for: W564: quartic theta remainder and weighted third-order midpoint rule.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMidpoint3
import TDLean.Constructive.CxThetaQuart

/-! ### W564: quartic theta remainder and weighted third-order midpoint rule

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_rem3q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem3q

/-- info: 'TDLean.Constructive.Cx.rexp_rem3q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_rem3q

/-- info: 'TDLean.Constructive.Cx.quart_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quart_rem

/-- info: 'TDLean.Constructive.Cx.intI_cub_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_cub_zero

/-- info: 'TDLean.Constructive.Cx.intI_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_four

/-- info: 'TDLean.Constructive.Cx.midpt3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.midpt3

