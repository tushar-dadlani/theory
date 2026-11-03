/-
  TDLean.Audit.ConstructiveWave681 -- axiom guards for: the left bound with the Stirling ratio (W681).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFELeftS

/-! ### `Cx.gam_conj_le`, `Cx.E_left_core2`, `Cx.fe_gam_ratio` (W681)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gam_conj_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_conj_le

/-- info: 'TDLean.Constructive.Cx.lgY_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgY_nonneg

/-- info: 'TDLean.Constructive.Cx.E_left_core2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E_left_core2

/-- info: 'TDLean.Constructive.Cx.fe_gam_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_gam_ratio
