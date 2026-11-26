/-
  TDLean.Audit.ConstructiveWave1397 -- axiom guards for: W1397: Lambda(s, chi) real on the critical line, line function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamLine

/-! ### W1397: Lambda(s, chi) real on the critical line, line function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cj_hT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_hT

/-- info: 'TDLean.Constructive.Cx.cj_Hv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Hv

/-- info: 'TDLean.Constructive.Cx.cj_IvC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_IvC

/-- info: 'TDLean.Constructive.Cx.cj_LamE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_LamE

/-- info: 'TDLean.Constructive.Cx.LamE_line_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamE_line_im

/-- info: 'TDLean.Constructive.Cx.LineFn.ofReal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.ofReal

/-- info: 'TDLean.Constructive.Cx.lamLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamLine

/-- info: 'TDLean.Constructive.Cx.lam_sgn_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_sgn_zero

/-- info: 'TDLean.Constructive.Cx.lamLine5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamLine5

