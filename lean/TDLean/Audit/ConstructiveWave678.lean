/-
  TDLean.Audit.ConstructiveWave678 -- axiom guards for: |(s−1)ζ_E(s)| ≤ X_L(T) left of the strip at height T (W678a).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFELeftT

/-! ### `Cx.EwT`, `Cx.FDT`, `Cx.E_left_T` (W678a)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.E_left_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E_left_T

/-- info: 'TDLean.Constructive.Cx.EwT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EwT

/-- info: 'TDLean.Constructive.Cx.FDT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FDT

/-- info: 'TDLean.Constructive.Cx.normI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normI

/-- info: 'TDLean.Constructive.Cx.hlf_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlf_lo
