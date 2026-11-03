/-
  TDLean.Audit.ConstructiveWave690 -- axiom guards for: certified quadrature and Turing's criterion with the near
  sides as hypotheses (W690).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringNum

/-! ### `Cx.R.integral_enc`, `Cx.logAbsU_enc`, `Cx.side_num_bd`, `Cx.turing_certify_dec_num` (W690)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.integral_le_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_le_on

/-- info: 'TDLean.Constructive.Cx.R.integral_ge_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_ge_on

/-- info: 'TDLean.Constructive.Cx.R.integral_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_enc

/-- info: 'TDLean.Constructive.Cx.pcEnd_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcEnd_abs

/-- info: 'TDLean.Constructive.Cx.R.log_ge_of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.log_ge_of_exp

/-- info: 'TDLean.Constructive.Cx.R.log_le_of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.log_le_of_exp

/-- info: 'TDLean.Constructive.Cx.logAbsU_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logAbsU_enc

/-- info: 'TDLean.Constructive.Cx.side_num_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_num_bd

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT_num

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom_num

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam_num

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec_num
