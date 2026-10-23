/-
  TDLean.Audit.ConstructiveWave301 -- axiom guards for: Constructive ladder -- W301-302: the contour for psi_1 (Cauchy integral formula at 1, Cauchy's theorem for Q, the sides) and psi_1(X) = X^2/2 + error.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPNTCont
import TDLean.Constructive.CxPNTPsi1
import TDLean.Constructive.CxPNTSides

/-! ### Constructive ladder -- W301-302: the contour for psi_1 (Cauchy integral formula at 1, Cauchy's theorem for Q, the sides) and psi_1(X) = X^2/2 + error

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rQ_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rQ_Lam

/-- info: 'TDLean.Constructive.Cx.holo_gz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_gz

/-- info: 'TDLean.Constructive.Cx.gz_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gz_one

/-- info: 'TDLean.Constructive.Cx.contour_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contour_val

/-- info: 'TDLean.Constructive.Cx.kern_far_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_far_gen

/-- info: 'TDLean.Constructive.Cx.kern_near_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_near_gen

/-- info: 'TDLean.Constructive.Cx.rint_sub_right2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sub_right2

/-- info: 'TDLean.Constructive.Cx.horiz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.horiz_bd

/-- info: 'TDLean.Constructive.Cx.left_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_bd

/-- info: 'TDLean.Constructive.Cx.PhiL_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiL_Lam

/-- info: 'TDLean.Constructive.Cx.Fz_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fz_line

/-- info: 'TDLean.Constructive.Cx.Fz_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fz_ucs

/-- info: 'TDLean.Constructive.Cx.psi1_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_bound

