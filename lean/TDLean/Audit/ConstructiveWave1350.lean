/-
  TDLean.Audit.ConstructiveWave1350 -- axiom guards for: W1350: Gauss sign tau = +sqrt N for N = 5, 8.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLMellin7

/-! ### W1350: Gauss sign tau = +sqrt N for N = 5, 8

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fix_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fix_alg

/-- info: 'TDLean.Constructive.Cx.eps_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_fix

/-- info: 'TDLean.Constructive.Cx.eps_eq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_eq_one

/-- info: 'TDLean.Constructive.Cx.LamChi_fe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_fe_one

/-- info: 'TDLean.Constructive.Cx.expneg_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expneg_le_of

/-- info: 'TDLean.Constructive.Cx.three_le_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.three_le_pi

/-- info: 'TDLean.Constructive.Cx.qNc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qNc

/-- info: 'TDLean.Constructive.Cx.qN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qN_le

/-- info: 'TDLean.Constructive.Cx.qtN_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtN_exp

/-- info: 'TDLean.Constructive.Cx.qtN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtN_bd

/-- info: 'TDLean.Constructive.Cx.exp_ge_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ge_of_sq

/-- info: 'TDLean.Constructive.Cx.qN_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qN_sq

/-- info: 'TDLean.Constructive.Cx.exp_ge_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ge_cert

/-- info: 'TDLean.Constructive.Cx.pi_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_nn

/-- info: 'TDLean.Constructive.Cx.psiNE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiNE_bd

/-- info: 'TDLean.Constructive.Cx.qtN0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtN0

/-- info: 'TDLean.Constructive.Cx.psiN_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiN_head

/-- info: 'TDLean.Constructive.Cx.psiN_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiN_tail

/-- info: 'TDLean.Constructive.Cx.psiN_tail0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiN_tail0

/-- info: 'TDLean.Constructive.Cx.psiN_hc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiN_hc0

/-- info: 'TDLean.Constructive.Cx.cert5_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert5_0

/-- info: 'TDLean.Constructive.Cx.cert5_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert5_1

/-- info: 'TDLean.Constructive.Cx.cert8_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert8_1

/-- info: 'TDLean.Constructive.Cx.cert8_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert8_3

/-- info: 'TDLean.Constructive.Cx.psi5_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi5_apart

/-- info: 'TDLean.Constructive.Cx.psi8_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi8_apart

/-- info: 'TDLean.Constructive.Cx.eps_one_chi5'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_one_chi5'

/-- info: 'TDLean.Constructive.Cx.eps_one_chi8a'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_one_chi8a'

/-- info: 'TDLean.Constructive.Cx.LamChi_fe_one_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_fe_one_chi5

/-- info: 'TDLean.Constructive.Cx.LamChi_fe_one_chi8a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_fe_one_chi8a

