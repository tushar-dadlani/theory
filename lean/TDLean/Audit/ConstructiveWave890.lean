/-
  TDLean.Audit.ConstructiveWave890 -- axiom guards for: ψ(1) = −γ for the tower s digamma and Euler s constant (psi_one); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiOne

/-! ### W890

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv_nat1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_nat1

/-- info: 'TDLean.Constructive.Cx.hqN1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hqN1

/-- info: 'TDLean.Constructive.Cx.sumI_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumI_one

/-- info: 'TDLean.Constructive.Cx.hqN1_tq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hqN1_tq

/-- info: 'TDLean.Constructive.Cx.log_nat1_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_nat1_re

/-- info: 'TDLean.Constructive.Cx.log_nat1_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_nat1_im

/-- info: 'TDLean.Constructive.Cx.qN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qN

/-- info: 'TDLean.Constructive.Cx.qN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qN_eqv

/-- info: 'TDLean.Constructive.Cx.phDD_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phDD_nat

/-- info: 'TDLean.Constructive.Cx.rho4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho4_le

/-- info: 'TDLean.Constructive.Cx.rho4_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho4_nonneg

/-- info: 'TDLean.Constructive.Cx.farOK_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farOK_fam

/-- info: 'TDLean.Constructive.Cx.psi1_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_fin

/-- info: 'TDLean.Constructive.Cx.q_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_abs_le

/-- info: 'TDLean.Constructive.Cx.psi_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_one
