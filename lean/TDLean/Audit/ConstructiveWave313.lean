/-
  TDLean.Audit.ConstructiveWave313 -- axiom guards for: Constructive ladder -- W313: explicit formula EF7a, |Gamma| bounded below at every height, the residue formula for zeta from height 5.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamAll
import TDLean.Constructive.CxEFAt

/-! ### Constructive ladder -- W313: explicit formula EF7a, |Gamma| bounded below at every height, the residue formula for zeta from height 5

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Gam_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_shift

/-- info: 'TDLean.Constructive.Cx.wprodK_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wprodK_norm

/-- info: 'TDLean.Constructive.Cx.gam_low_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_low_sh

/-- info: 'TDLean.Constructive.Cx.gam_low_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_low_all

/-- info: 'TDLean.Constructive.Cx.refl_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_low

/-- info: 'TDLean.Constructive.Cx.zeta_box_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_box_at
