/-
  TDLean.Audit.ConstructiveWave387 -- axiom guards for: Constructive ladder -- W387-388: the chain of disks, |G| bounded below polynomially in A.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogChain
import TDLean.Constructive.CxLogChain2

/-! ### Constructive ladder -- W387-388: the chain of disks, |G| bounded below polynomially in A

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_re_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_re_le'

/-- info: 'TDLean.Constructive.Cx.LogHyp.log_bc'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.log_bc'

/-- info: 'TDLean.Constructive.Cx.LogHyp.disk_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.disk_step

/-- info: 'TDLean.Constructive.Cx.exp_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lin_le

/-- info: 'TDLean.Constructive.Cx.ChainHyp.disk_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.disk_reg

/-- info: 'TDLean.Constructive.Cx.ChainHyp.q_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.q_eps

/-- info: 'TDLean.Constructive.Cx.ChainHyp.chain_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.chain_step

/-- info: 'TDLean.Constructive.Cx.ChainHyp.chain_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ChainHyp.chain_low

