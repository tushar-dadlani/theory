/-
  TDLean.Audit.ConstructiveWave97 -- axiom guards for: Constructive ladder --
  integrals over the boundary of a rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRectInt

/-! ### Constructive ladder -- locality, gluing, linearity, bound, affine functions

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.pt_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pt_mem

/-- info: 'TDLean.Constructive.Cx.intI_congr_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_congr_on

/-- info: 'TDLean.Constructive.Cx.rint_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_congr

/-- info: 'TDLean.Constructive.Cx.rint_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_add

/-- info: 'TDLean.Constructive.Cx.rint_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_neg

/-- info: 'TDLean.Constructive.Cx.glueV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glueV

/-- info: 'TDLean.Constructive.Cx.glueH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glueH

/-- info: 'TDLean.Constructive.Cx.rint_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_bound

/-- info: 'TDLean.Constructive.Cx.rint_aff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_aff
