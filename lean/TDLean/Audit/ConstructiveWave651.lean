/-
  TDLean.Audit.ConstructiveWave651 -- axiom guards for: the Γ-factor rectangles of Turing's bound (W651).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringGam

/-! ### the Γ-factor rectangles of Turing's bound (W651)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam

/-- info: 'TDLean.Constructive.Cx.grow_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grow_DB

/-- info: 'TDLean.Constructive.Cx.grow2_GD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grow2_GD
