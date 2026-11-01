/-
  TDLean.Audit.ConstructiveWave655 -- axiom guards for: σ₀ = 4, the right edge of Turing's rectangle (W655).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaRight
import TDLean.Constructive.CxTuringFar

/-! ### σ₀ = 4 (W655)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_near_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_near_exp

/-- info: 'TDLean.Constructive.Cx.rpow1_two_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow1_two_le

/-- info: 'TDLean.Constructive.Cx.zeta_near_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_near_one

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far
