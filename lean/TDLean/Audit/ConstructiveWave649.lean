/-
  TDLean.Audit.ConstructiveWave649 -- axiom guards for: Turing's completeness criterion at the unconditional heights (W649).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringLogT

/-! ### Turing's completeness criterion at the unconditional heights (W649)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT
