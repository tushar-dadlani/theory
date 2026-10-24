/-
  TDLean.Audit.ConstructiveWave319 -- axiom guards for: Constructive ladder -- W319: explicit formula EF7d-d, the left rectangle [x1, 9/8] x [-Y, Y].

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeft

/-! ### Constructive ladder -- W319: explicit formula EF7d-d, the left rectangle [x1, 9/8] x [-Y, Y]

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fatB0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fatB0

/-- info: 'TDLean.Constructive.Cx.zeta_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_stack

/-- info: 'TDLean.Constructive.Cx.in_rconj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_rconj

/-- info: 'TDLean.Constructive.Cx.rint_vsplit_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_vsplit_T

/-- info: 'TDLean.Constructive.Cx.rint_conj_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_conj_T

/-- info: 'TDLean.Constructive.Cx.left_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_stack
