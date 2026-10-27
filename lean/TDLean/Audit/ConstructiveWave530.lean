/-
  TDLean.Audit.ConstructiveWave530 -- axiom guards for: The two halves of int |k|^2 (Selberg D30).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDhalf

/-! ### The two halves of int |k|^2 (Selberg D30)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dyad_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_k

/-- info: 'TDLean.Constructive.Cx.kmol_pos_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmol_pos_pt

/-- info: 'TDLean.Constructive.Cx.kmol_neg_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmol_neg_pt

