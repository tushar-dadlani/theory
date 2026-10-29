/-
  TDLean.Audit.ConstructiveWave585 -- axiom guards for: Constructive W585: Riemann–Siegel RS1–RS3a, the rotated representation of Λ₀.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSRot
import TDLean.Constructive.CxRSRotate
import TDLean.Constructive.CxRSTheta
import TDLean.Constructive.CxRSThetaHolo

/-! ### Constructive W585: Riemann–Siegel RS1–RS3a, the rotated representation of Λ₀

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rHS_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_bd

/-- info: 'TDLean.Constructive.Cx.rpow2_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow2_small

/-- info: 'TDLean.Constructive.Cx.rside_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rside_small

/-- info: 'TDLean.Constructive.Cx.rHS_bottom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_bottom

/-- info: 'TDLean.Constructive.Cx.rHS_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rHS_top

/-- info: 'TDLean.Constructive.Cx.hint_rotate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hint_rotate

/-- info: 'TDLean.Constructive.Cx.strip_DK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_DK

/-- info: 'TDLean.Constructive.Cx.tmC_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmC_strip

/-- info: 'TDLean.Constructive.Cx.Psi_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Psi_strip

/-- info: 'TDLean.Constructive.Cx.rs_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_quad

/-- info: 'TDLean.Constructive.Cx.exp_absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_absorb

/-- info: 'TDLean.Constructive.Cx.Hth_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hth_decay

/-- info: 'TDLean.Constructive.Cx.linD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linD

/-- info: 'TDLean.Constructive.Cx.expLin_rHS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expLin_rHS

/-- info: 'TDLean.Constructive.Cx.Hth_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hth_deriv

/-- info: 'TDLean.Constructive.Cx.Hth_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hth_ucs

/-- info: 'TDLean.Constructive.Cx.Gv_eq_Hth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gv_eq_Hth

/-- info: 'TDLean.Constructive.Cx.Iw_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_rot

/-- info: 'TDLean.Constructive.Cx.dLim_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_conj

/-- info: 'TDLean.Constructive.Cx.HInt_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_conj

/-- info: 'TDLean.Constructive.Cx.Iw_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_conj

/-- info: 'TDLean.Constructive.Cx.Lz_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_rot

/-- info: 'TDLean.Constructive.Cx.Lz_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_line

/-- info: 'TDLean.Constructive.Cx.Xi_line_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_line_rot

