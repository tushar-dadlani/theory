/-
  TDLean.Audit.ConstructiveWave295 -- axiom guards for: Constructive ladder -- W294f-295: Landau away from zeros; the zero-free region sigma - beta >= 4/K conditional on the precision.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFCore
import TDLean.Constructive.CxZFPointFree

/-! ### Constructive ladder -- W294f-295: Landau away from zeros; the zero-free region sigma - beta >= 4/K conditional on the precision

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fin_lemma2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin_lemma2

/-- info: 'TDLean.Constructive.Cx.point_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.point_free

/-- info: 'TDLean.Constructive.Cx.zf_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_core

