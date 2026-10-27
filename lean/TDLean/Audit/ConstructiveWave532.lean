/-
  TDLean.Audit.ConstructiveWave532 -- axiom guards for: int|k|^2 for the mollified kernel, all pieces inserted (Selberg D32).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDmol

/-! ### int|k|^2 for the mollified kernel, all pieces inserted (Selberg D32)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.K_theta'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_theta'

/-- info: 'TDLean.Constructive.Cx.Pmd_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pmd_pos

/-- info: 'TDLean.Constructive.Cx.D_mol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_mol

