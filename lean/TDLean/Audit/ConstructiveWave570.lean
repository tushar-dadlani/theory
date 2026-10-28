/-
  TDLean.Audit.ConstructiveWave570 -- axiom guards for: W570: the phase of the Gamma factor on the critical line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirPhase

/-! ### W570: the phase of the Gamma factor on the critical line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gam_gpt_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_gpt_fact

/-- info: 'TDLean.Constructive.Cx.Sx_gpt_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sx_gpt_im

/-- info: 'TDLean.Constructive.Cx.stirC_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirC_real

/-- info: 'TDLean.Constructive.Cx.zGam_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zGam_phase

/-- info: 'TDLean.Constructive.Cx.xi_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_phase

/-- info: 'TDLean.Constructive.Cx.xi_nonneg_of_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_nonneg_of_phase

/-- info: 'TDLean.Constructive.Cx.xi_nonpos_of_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_nonpos_of_phase

/-- info: 'TDLean.Constructive.Cx.phE_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phE_im

