/-
  TDLean.Audit.ConstructiveWave788 -- axiom guards for: the three-lines theorem for a vertical strip (W788): `F` holomorphic on every rectangle of the
  strip `a ≤ Re z ≤ X`, of exponential type, `|F|² ≤ 1` on `Re z = a` and `exp(2κ(X − a))·|F|² ≤ 1` on
  `Re z = X` for a rational `κ` of either sign -- then `exp(2κ(Re z − a))·|F(z)|² ≤ 1` on the strip
  (`Cx.strip_three`). Route: `Cx.strip_pl` (W787) for `F(z)·exp(κ(z − a))` (`Cx.plLns`, `Cx.plLinBd`). An
  unconditional tool of complex analysis; it says nothing about the zeros of ζ

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPLThree

/-! ### W788

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.plLre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plLre

/-- info: 'TDLean.Constructive.Cx.plLns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plLns

/-- info: 'TDLean.Constructive.Cx.plLinBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plLinBd

/-- info: 'TDLean.Constructive.Cx.strip_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_three
