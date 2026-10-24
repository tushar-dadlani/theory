/-
  TDLean.Audit.ConstructiveWave357 -- axiom guards for: Constructive ladder -- W357: EF11p, the left rectangle topped by the Landau line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftResL

/-! ### Constructive ladder -- W357: EF11p, the left rectangle topped by the Landau line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.left_res_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_res_L
