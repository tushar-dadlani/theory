/-
  TDLean.Audit.ConstructiveWave1342 -- axiom guards for: W1342: weighted Psi of a character, continuity (psiw_close), rational identity r Psi_w(r^2/N^2) = tau Psi_w(1/r^2) (theta_chi_rat); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThChi3

/-! ### W1342: weighted Psi of a character, continuity (psiw_close), rational identity r Psi_w(r^2/N^2) = tau Psi_w(1/r^2) (theta_chi_rat); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ptw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptw

/-- info: 'TDLean.Constructive.Cx.ptw_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptw_dbound

/-- info: 'TDLean.Constructive.Cx.mul_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_sub_alg

/-- info: 'TDLean.Constructive.Cx.ptw_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptw_diff

/-- info: 'TDLean.Constructive.Cx.dLim_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_near

/-- info: 'TDLean.Constructive.Cx.psiw_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiw_close

/-- info: 'TDLean.Constructive.Cx.vN_bd'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vN_bd'

/-- info: 'TDLean.Constructive.Cx.dbound_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_succ

/-- info: 'TDLean.Constructive.Cx.dLim_drop0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_drop0

/-- info: 'TDLean.Constructive.Cx.vN_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vN_zero

/-- info: 'TDLean.Constructive.Cx.thetaC_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaC_psi

/-- info: 'TDLean.Constructive.Cx.thetaD_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaD_psi

/-- info: 'TDLean.Constructive.Cx.gA_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_inv

/-- info: 'TDLean.Constructive.Cx.rearr4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rearr4

/-- info: 'TDLean.Constructive.Cx.gx_chi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gx_chi

/-- info: 'TDLean.Constructive.Cx.theta_chi_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_chi_rat

