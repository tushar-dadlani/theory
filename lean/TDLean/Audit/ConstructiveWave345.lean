/-
  TDLean.Audit.ConstructiveWave345 -- axiom guards for: Constructive ladder -- W345: EF11d, the digamma bound at every height.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDigammaBd

/-! ### Constructive ladder -- W345: EF11d, the digamma bound at every height

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psi_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_all

/-- info: 'TDLean.Constructive.Cx.psi_shiftA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_shiftA

/-- info: 'TDLean.Constructive.Cx.lgD_log_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgD_log_bd
