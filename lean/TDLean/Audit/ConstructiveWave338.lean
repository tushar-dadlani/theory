/-
  TDLean.Audit.ConstructiveWave338 -- axiom guards for: Constructive ladder -- W338: EF10g, the zeta budget with a free gap factor.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudgetPig

/-! ### Constructive ladder -- W338: EF10g, the zeta budget with a free gap factor

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bqA_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bqA_pos

/-- info: 'TDLean.Constructive.Cx.bq_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_lin

/-- info: 'TDLean.Constructive.Cx.bq_hlam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_hlam

/-- info: 'TDLean.Constructive.Cx.bq_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_key

/-- info: 'TDLean.Constructive.Cx.bq_hD2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_hD2
