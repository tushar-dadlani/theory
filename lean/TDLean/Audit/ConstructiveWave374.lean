/-
  TDLean.Audit.ConstructiveWave374 -- axiom guards for: Constructive ladder -- W374: the psi_1 contour on the region sigma >= 1 - c/log T.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUDeriv
import TDLean.Constructive.CxUPsi1
import TDLean.Constructive.CxUQ

/-! ### Constructive ladder -- W374: the psi_1 contour on the region sigma >= 1 - c/log T

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uq_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uq_deriv

/-- info: 'TDLean.Constructive.Cx.uq_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uq_ucs

/-- info: 'TDLean.Constructive.Cx.ucover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucover

/-- info: 'TDLean.Constructive.Cx.udT_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.udT_num

/-- info: 'TDLean.Constructive.Cx.zeta_log_regU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_log_regU

/-- info: 'TDLean.Constructive.Cx.q_farU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_farU

/-- info: 'TDLean.Constructive.Cx.q_nearU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_nearU

/-- info: 'TDLean.Constructive.Cx.qTotU_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qTotU_bd

/-- info: 'TDLean.Constructive.Cx.contour_valP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contour_valP

/-- info: 'TDLean.Constructive.Cx.horiz_bdP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.horiz_bdP

/-- info: 'TDLean.Constructive.Cx.left_bdP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_bdP

/-- info: 'TDLean.Constructive.Cx.PhiLU_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiLU_Lam

/-- info: 'TDLean.Constructive.Cx.psi1_boundU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_boundU

