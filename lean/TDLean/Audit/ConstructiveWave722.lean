/-
  TDLean.Audit.ConstructiveWave722 -- axiom guards for: the sharp log-integral (sharp Turing sides 5) (W722).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogSharp

/-! ### W722

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logC_eqv_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logC_eqv_log

/-- info: 'TDLean.Constructive.Cx.logC_mono_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logC_mono_ge

/-- info: 'TDLean.Constructive.Cx.log_tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_tan

/-- info: 'TDLean.Constructive.Cx.phi_tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_tan

/-- info: 'TDLean.Constructive.Cx.phi2_tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi2_tan

/-- info: 'TDLean.Constructive.Cx.phiQ_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phiQ_nonpos

/-- info: 'TDLean.Constructive.Cx.q_le_sub_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_le_sub_bd

/-- info: 'TDLean.Constructive.Cx.q_le_sub_bd'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_le_sub_bd'

/-- info: 'TDLean.Constructive.Cx.int_abs_rgt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_abs_rgt

/-- info: 'TDLean.Constructive.Cx.int_abs_lft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_abs_lft

/-- info: 'TDLean.Constructive.Cx.lnAbs_ge_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnAbs_ge_rho

/-- info: 'TDLean.Constructive.Cx.int_lnAbs_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_lnAbs_sharp
