/-
  TDLean.Audit.ConstructiveWave509 -- axiom guards for: Selberg D9 — one off-diagonal pair.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOffD

/-! ### Selberg D9 — one off-diagonal pair

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.alF_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alF_ab

/-- info: 'TDLean.Constructive.Cx.alF_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alF_diff

/-- info: 'TDLean.Constructive.Cx.imz_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.imz_ge

/-- info: 'TDLean.Constructive.Cx.offd_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.offd_pair

