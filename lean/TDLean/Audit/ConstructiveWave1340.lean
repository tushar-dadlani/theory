/-
  TDLean.Audit.ConstructiveWave1340 -- axiom guards for: W1340: tools for character theta functions, rescaled Gaussians (gG_resR, gG_resL), finite sums of series (esum_dLim); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThChi1

/-! ### W1340: tools for character theta functions, rescaled Gaussians (gG_resR, gG_resL), finite sums of series (esum_dLim); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gG_eq_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_eq_of

/-- info: 'TDLean.Constructive.Cx.qSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSq

/-- info: 'TDLean.Constructive.Cx.gG_resR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_resR

/-- info: 'TDLean.Constructive.Cx.gG_resL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_resL

/-- info: 'TDLean.Constructive.Cx.dbound_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_esum

/-- info: 'TDLean.Constructive.Cx.esum_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_dLim

/-- info: 'TDLean.Constructive.Cx.eQ_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ_phase

/-- info: 'TDLean.Constructive.Cx.half_eqvC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_eqvC

