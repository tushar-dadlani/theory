/-
  TDLean.Audit.ConstructiveWave1050 -- axiom guards for: liL is the coefficient sequence of φ′/φ for φ(z) = ξ(1/(1−z)) (li_phi_ser, li_unique); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiIdent

/-! ### W1050

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.li_phi_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_phi_ser

/-- info: 'TDLean.Constructive.Cx.lu_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lu_half

/-- info: 'TDLean.Constructive.Cx.lu_zadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lu_zadd

/-- info: 'TDLean.Constructive.Cx.li_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_unique
