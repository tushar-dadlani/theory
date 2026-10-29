/-
  TDLean.Audit.ConstructiveWave586 -- axiom guards for: Constructive W586: Riemann–Siegel RS3b, the identity theorem and the theta functional equation on the arc.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIdentThm
import TDLean.Constructive.CxThetaArc
import TDLean.Constructive.CxThetaCFE

/-! ### Constructive W586: Riemann–Siegel RS3b, the identity theorem and the theta functional equation on the arc

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tcoef_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_bd

/-- info: 'TDLean.Constructive.Cx.rs_tail_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_tail_bd

/-- info: 'TDLean.Constructive.Cx.rs_coef_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_coef_small

/-- info: 'TDLean.Constructive.Cx.rs_coef_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_coef_zero

/-- info: 'TDLean.Constructive.Cx.ident_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ident_disc

/-- info: 'TDLean.Constructive.Cx.ThF_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThF_deriv

/-- info: 'TDLean.Constructive.Cx.ThF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThF_bd

/-- info: 'TDLean.Constructive.Cx.ThF_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThF_ucs

/-- info: 'TDLean.Constructive.Cx.ThF_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThF_real

/-- info: 'TDLean.Constructive.Cx.disc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.disc_zero

/-- info: 'TDLean.Constructive.Cx.chain_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_zero

/-- info: 'TDLean.Constructive.Cx.cover_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover_zero

/-- info: 'TDLean.Constructive.Cx.ThF_arc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ThF_arc

/-- info: 'TDLean.Constructive.Cx.theta_fe_arc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_fe_arc

