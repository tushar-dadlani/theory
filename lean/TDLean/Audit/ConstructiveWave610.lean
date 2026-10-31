/-
  TDLean.Audit.ConstructiveWave610 -- axiom guards for: log |F| along a vertical side (W610).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideV

/-! ### log |F| along a vertical side (W610)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.side_v_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_v_alg

/-- info: 'TDLean.Constructive.Cx.sideUv_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUv_ucOn

/-- info: 'TDLean.Constructive.Cx.sideUv_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUv_deriv

