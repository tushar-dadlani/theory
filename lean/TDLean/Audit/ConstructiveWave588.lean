/-
  TDLean.Audit.ConstructiveWave588 -- axiom guards for: Riemann-Siegel RS4: incomplete-gamma integrals along the ray, the rotated Gamma integral, and the series form of Xi (W588).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSGam
import TDLean.Constructive.CxRSGamRot
import TDLean.Constructive.CxRSSeries

/-! ### Riemann-Siegel RS4: incomplete-gamma integrals along the ray, the rotated Gamma integral, and the series form of Xi (W588)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.absorb_kappa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absorb_kappa

/-- info: 'TDLean.Constructive.Cx.eE_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_rdecay

/-- info: 'TDLean.Constructive.Cx.eE_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_tdecay

/-- info: 'TDLean.Constructive.Cx.hint_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hint_ftc

/-- info: 'TDLean.Constructive.Cx.Tint_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tint_rec

/-- info: 'TDLean.Constructive.Cx.Lneg_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lneg_rec

/-- info: 'TDLean.Constructive.Cx.Tint_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tint_bd

/-- info: 'TDLean.Constructive.Cx.Lneg_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lneg_bd

/-- info: 'TDLean.Constructive.Cx.vpiece_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vpiece_refl

/-- info: 'TDLean.Constructive.Cx.lint_rotate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lint_rotate

/-- info: 'TDLean.Constructive.Cx.Hrot_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hrot_deriv

/-- info: 'TDLean.Constructive.Cx.Hrot_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hrot_decay

/-- info: 'TDLean.Constructive.Cx.Gam_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_rot

/-- info: 'TDLean.Constructive.Cx.ray_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ray_term

/-- info: 'TDLean.Constructive.Cx.ray_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ray_term_bd

/-- info: 'TDLean.Constructive.Cx.Tser_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tser_dbound

/-- info: 'TDLean.Constructive.Cx.ray_tail_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ray_tail_bd

/-- info: 'TDLean.Constructive.Cx.Jrot_series' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Jrot_series

/-- info: 'TDLean.Constructive.Cx.Xi_rs_series' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_rs_series

