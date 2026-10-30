/-
  TDLean.Audit.ConstructiveWave589 -- axiom guards for: Riemann-Siegel RS4c: the Stirling constant numerically and Re log Gamma on the critical line (W589).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirConst
import TDLean.Constructive.CxStirConst1000

/-! ### Riemann-Siegel RS4c: the Stirling constant numerically and Re log Gamma on the critical line (W589)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_sq2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_sq2

/-- info: 'TDLean.Constructive.Cx.dLim_re_le_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_re_le_part

/-- info: 'TDLean.Constructive.Cx.rk_re_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_re_X

/-- info: 'TDLean.Constructive.Cx.rhoA_re_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_re_bd

/-- info: 'TDLean.Constructive.Cx.rhoA_re_bd'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_re_bd'

/-- info: 'TDLean.Constructive.Cx.rhoA_im_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_im_real

/-- info: 'TDLean.Constructive.Cx.phk0_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phk0_re

/-- info: 'TDLean.Constructive.Cx.stir_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_box

/-- info: 'TDLean.Constructive.Cx.logGam_re_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logGam_re_box

/-- info: 'TDLean.Constructive.Cx.stirD1000_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirD1000_ok

/-- info: 'TDLean.Constructive.Cx.stir_bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_bracket

