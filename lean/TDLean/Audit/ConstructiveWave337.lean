/-
  TDLean.Audit.ConstructiveWave337 -- axiom guards for: Constructive ladder -- W337: EF10f, from the model's p'/p to G'/G.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogdTransfer

/-! ### Constructive ladder -- W337: EF10f, from the model's p'/p to G'/G

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logd_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_line

/-- info: 'TDLean.Constructive.Cx.logd_line_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_line_bd

/-- info: 'TDLean.Constructive.Cx.poly_line2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_line2

/-- info: 'TDLean.Constructive.Cx.zeta_below2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_below2
