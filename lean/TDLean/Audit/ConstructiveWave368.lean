/-
  TDLean.Audit.ConstructiveWave368 -- axiom guards for: Constructive ladder -- W368: Re L(s) >= -L(sigma), the model's root sum at s1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamRe

/-! ### Constructive ladder -- W368: Re L(s) >= -L(sigma), the model's root sum at s1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lam_re_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_re_lower

/-- info: 'TDLean.Constructive.Cx.point_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.point_W
