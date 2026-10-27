/-
  TDLean.Audit.ConstructiveWave527 -- axiom guards for: Comparing integrals piece by piece (Selberg D27).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIntChain

/-! ### Comparing integrals piece by piece (Selberg D27)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_re_mono'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_mono'

/-- info: 'TDLean.Constructive.Cx.intI_chain_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_chain_le

/-- info: 'TDLean.Constructive.Cx.intI_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_sub_le

/-- info: 'TDLean.Constructive.Cx.div_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div_mq

/-- info: 'TDLean.Constructive.Cx.K_le_wv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_le_wv

/-- info: 'TDLean.Constructive.Cx.ksq_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ksq_P

