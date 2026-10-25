/-
  TDLean.Audit.ConstructiveWave383 -- axiom guards for: Constructive ladder -- W383-384: a holomorphic logarithm of a function apart from 0, along segments.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogF
import TDLean.Constructive.CxLogF2

/-! ### Constructive ladder -- W383-384: a holomorphic logarithm of a function apart from 0, along segments

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LogHyp.pS_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.pS_D

/-- info: 'TDLean.Constructive.Cx.LogHyp.pS_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.pS_step

/-- info: 'TDLean.Constructive.Cx.LogHyp.uS_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.uS_small

/-- info: 'TDLean.Constructive.Cx.LogHyp.exp_esum_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.exp_esum_tel

/-- info: 'TDLean.Constructive.Cx.LogHyp.exp_lgS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.exp_lgS

/-- info: 'TDLean.Constructive.Cx.exp_re_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_re_le_norm

/-- info: 'TDLean.Constructive.Cx.LogHyp.ratio_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.ratio_lip

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_lip

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_add

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_hasDeriv

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_c0

/-- info: 'TDLean.Constructive.Cx.LogHyp.lgS_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.lgS_re_le

