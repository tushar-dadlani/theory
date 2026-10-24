/-
  TDLean.Audit.ConstructiveWave344 -- axiom guards for: Constructive ladder -- W344: EF11c, psi = log w - 1/(2w) + O(1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDigammaStir

/-! ### Constructive ladder -- W344: EF11c, psi = log w - 1/(2w) + O(1)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psi_stir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_stir

/-- info: 'TDLean.Constructive.Cx.F_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_ratio

/-- info: 'TDLean.Constructive.Cx.Fs_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fs_hasDeriv
