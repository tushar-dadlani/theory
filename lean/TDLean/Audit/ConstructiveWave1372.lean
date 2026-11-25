/-
  TDLean.Audit.ConstructiveWave1372 -- axiom guards for: W1372: the kernel integrand on the right edge in arithmetic form.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl9

/-! ### W1372: the kernel integrand on the right edge in arithmetic form

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wFh_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_arith

/-- info: 'TDLean.Constructive.Cx.wFh_arithO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_arithO

/-- info: 'TDLean.Constructive.Cx.wFh_arith_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_arith_chi5

/-- info: 'TDLean.Constructive.Cx.wFh_arith_chi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh_arith_chi3

