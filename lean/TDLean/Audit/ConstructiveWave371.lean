/-
  TDLean.Audit.ConstructiveWave371 -- axiom guards for: Constructive ladder -- W371: the zero-free region for the model roots, widened.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFWide

/-! ### Constructive ladder -- W371: the zero-free region for the model roots, widened

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zf_model_gen_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_model_gen_w

/-- info: 'TDLean.Constructive.Cx.point_root_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.point_root_w
