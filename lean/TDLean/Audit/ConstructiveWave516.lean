/-
  TDLean.Audit.ConstructiveWave516 -- axiom guards for: Selberg D16 — diagonal main terms sum to S(0), S(eps).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuadS

/-! ### Selberg D16 — diagonal main terms sum to S(0), S(eps)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sum4_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum4_swap

/-- info: 'TDLean.Constructive.Cx.quad_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_S0

/-- info: 'TDLean.Constructive.Cx.quad_Sε' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_Sε

