/-
  TDLean.Audit.ConstructiveWave1097 -- axiom guards for: the Turán inequalities for the Taylor coefficients of Ξ, for every n (jg_E, jg_LC, turan_all); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgTuranAll

/-! ### W1097

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jt_ok0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_ok0

/-- info: 'TDLean.Constructive.Cx.jt_hat0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_hat0

/-- info: 'TDLean.Constructive.Cx.jt_b0lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_b0lo

/-- info: 'TDLean.Constructive.Cx.jt_b0hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_b0hi

/-- info: 'TDLean.Constructive.Cx.jt_b2lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_b2lo

/-- info: 'TDLean.Constructive.Cx.jt_b2hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_b2hi

/-- info: 'TDLean.Constructive.Cx.jk_val0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jk_val0

/-- info: 'TDLean.Constructive.Cx.jg_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_E

/-- info: 'TDLean.Constructive.Cx.jg_LC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_LC

/-- info: 'TDLean.Constructive.Cx.turan_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turan_all
