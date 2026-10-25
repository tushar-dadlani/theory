/-
  TDLean.Audit.ConstructiveWave401 -- axiom guards for: Constructive ladder -- W401: the sides of the Perron contour; psi in a zero-free half-plane before the numbers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHSides

/-! ### Constructive ladder -- W401: the sides of the Perron contour; psi in a zero-free half-plane before the numbers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_mul_inv_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_inv_le2

/-- info: 'TDLean.Constructive.Cx.ratio_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ratio_le

/-- info: 'TDLean.Constructive.Cx.kern_far_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_far_q

/-- info: 'TDLean.Constructive.Cx.rint_sub_right3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sub_right3

/-- info: 'TDLean.Constructive.Cx.ZFC.gqT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.gqT_bd

/-- info: 'TDLean.Constructive.Cx.ZFC.top_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.top_bd

/-- info: 'TDLean.Constructive.Cx.ZFC.bot_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.bot_bd

/-- info: 'TDLean.Constructive.Cx.ZFC.left_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.left_pt

/-- info: 'TDLean.Constructive.Cx.ZFC.left_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.left_int

/-- info: 'TDLean.Constructive.Cx.ZFC.fx_gfac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.fx_gfac

/-- info: 'TDLean.Constructive.Cx.ZFC.zfh_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.zfh_psi

