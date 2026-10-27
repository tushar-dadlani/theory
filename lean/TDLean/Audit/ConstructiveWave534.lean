/-
  TDLean.Audit.ConstructiveWave534 -- axiom guards for: The second moment int|K|^2 (Selberg M2).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxM2

/-! ### The second moment int|K|^2 (Selberg M2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_sub_le0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_sub_le0

/-- info: 'TDLean.Constructive.Cx.M2_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.M2_half

/-- info: 'TDLean.Constructive.Cx.M2_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.M2_split

/-- info: 'TDLean.Constructive.Cx.M2_mol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.M2_mol

