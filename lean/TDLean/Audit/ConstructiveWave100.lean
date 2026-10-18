/-
  TDLean.Audit.ConstructiveWave100 -- axiom guards for: Constructive ladder --
  the Cauchy integral formula for rectangles.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRectCIF

/-! ### Constructive ladder -- far rectangles vanish, the square estimate, the formula

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rint_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_cmul

/-- info: 'TDLean.Constructive.Cx.rint_congr_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_congr_bd

/-- info: 'TDLean.Constructive.Cx.kern_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_far

/-- info: 'TDLean.Constructive.Cx.far_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_zero

/-- info: 'TDLean.Constructive.Cx.square_est' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.square_est

/-- info: 'TDLean.Constructive.Cx.rect_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rect_cif
