/-
  TDLean.Audit.ConstructiveWave99 -- axiom guards for: Constructive ladder --
  the winding number of a square.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinding

/-! ### Constructive ladder -- a total kernel for 1/(z-p) and the arctan computation of the winding number

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kern_eq_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_eq_inv

/-- info: 'TDLean.Constructive.Cx.side_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_h

/-- info: 'TDLean.Constructive.Cx.side_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_v

/-- info: 'TDLean.Constructive.Cx.arc_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arc_int

/-- info: 'TDLean.Constructive.Cx.kern_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_ucs

/-- info: 'TDLean.Constructive.Cx.R.two_arctan_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.two_arctan_one

/-- info: 'TDLean.Constructive.Cx.winding_square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.winding_square
