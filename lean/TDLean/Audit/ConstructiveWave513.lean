/-
  TDLean.Audit.ConstructiveWave513 -- axiom guards for: Selberg D13 — the diagonal of one pair of pairs.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDiagB
import TDLean.Constructive.CxEEmod

/-! ### Selberg D13 — the diagonal of one pair of pairs

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.eKf_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eKf_hd

/-- info: 'TDLean.Constructive.Cx.eE_hasDerivRM'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_hasDerivRM'

/-- info: 'TDLean.Constructive.Cx.eE_uci'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eE_uci'

/-- info: 'TDLean.Constructive.Cx.qt_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qt_tail

/-- info: 'TDLean.Constructive.Cx.dsp_step2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsp_step2

/-- info: 'TDLean.Constructive.Cx.GrP_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GrP_pt

/-- info: 'TDLean.Constructive.Cx.diag_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_block

