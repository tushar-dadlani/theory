/-
  TDLean.Audit.ConstructiveWave129 -- axiom guards for: Constructive ladder --
  integrals of series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineSeries

/-! ### Constructive ladder -- `∫ Σ = Σ ∫`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dLim_tail_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_tail_real

/-- info: 'TDLean.Constructive.Cx.dLim_norm_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_norm_real

/-- info: 'TDLean.Constructive.Cx.HInt_diff_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_diff_le

/-- info: 'TDLean.Constructive.Cx.HInt_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_dsum

/-- info: 'TDLean.Constructive.Cx.locuc_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_tsum

/-- info: 'TDLean.Constructive.Cx.tdecay_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdecay_tsum

/-- info: 'TDLean.Constructive.Cx.HInt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_le

/-- info: 'TDLean.Constructive.Cx.HInt_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_tsum

/-- info: 'TDLean.Constructive.Cx.LInt_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_tsum
