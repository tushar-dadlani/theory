/-
  TDLean.Audit.ConstructiveWave496 -- axiom guards for: P2 (Selberg): Plancherel inequality, final form.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanch9

/-! ### P2 (Selberg): Plancherel inequality, final form

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sumRS_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumRS_le

/-- info: 'TDLean.Constructive.Cx.GTk_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GTk_uci

/-- info: 'TDLean.Constructive.Cx.I2_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I2_uci

/-- info: 'TDLean.Constructive.Cx.planch_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.planch_final

