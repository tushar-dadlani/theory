/-
  TDLean.Audit.ConstructiveWave112 -- axiom guards for: Constructive ladder --
  splitting Newman's contour.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanSplit

/-! ### Constructive ladder -- splitting Newman's contour

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Fn_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fn_eq

/-- info: 'TDLean.Constructive.Cx.nkern_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nkern_ucs

/-- info: 'TDLean.Constructive.Cx.Fn_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fn_ucs

/-- info: 'TDLean.Constructive.Cx.Gt_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gt_ucs

/-- info: 'TDLean.Constructive.Cx.St_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.St_ucs

/-- info: 'TDLean.Constructive.Cx.St_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.St_cauchy

/-- info: 'TDLean.Constructive.Cx.split_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split_eq
