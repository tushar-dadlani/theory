/-
  TDLean.Audit.ConstructiveWave598 -- axiom guards for: Monotonicity of the real integral (W598).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIntMono

/-! ### Monotonicity of the real integral (W598)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.RS_le_RS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.RS_le_RS

/-- info: 'TDLean.Constructive.Cx.R.integral_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_mono

