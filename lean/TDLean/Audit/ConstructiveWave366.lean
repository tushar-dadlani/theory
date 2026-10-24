/-
  TDLean.Audit.ConstructiveWave366 -- axiom guards for: Constructive ladder -- W366: the zero-free region for the model roots.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFModel

/-! ### Constructive ladder -- W366: the zero-free region for the model roots

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zero_free_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_model

/-- info: 'TDLean.Constructive.Cx.zf_core_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_core_root
