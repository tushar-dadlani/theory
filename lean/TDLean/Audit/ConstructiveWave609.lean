/-
  TDLean.Audit.ConstructiveWave609 -- axiom guards for: The real part of the first moment along a horizontal side (W609).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideRe

/-! ### The real part of the first moment along a horizontal side (W609)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wF1_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF1_re

/-- info: 'TDLean.Constructive.Cx.side_re_ibp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_re_ibp

