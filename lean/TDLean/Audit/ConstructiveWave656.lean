/-
  TDLean.Audit.ConstructiveWave656 -- axiom guards for: the rate of ζ on Re s ≥ 1 + 1/(j+1) is the Möbius one,
  zK 7 = 19 (W656).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLowMu
import TDLean.Constructive.CxTuringFar

/-! ### zK = the Möbius rate (W656)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lower

/-- info: 'TDLean.Constructive.Cx.zeta_lower_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lower_euler

/-- info: 'TDLean.Constructive.Cx.box_zeta_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_zeta_E

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far

/-! ### The constant ledger, checked by evaluation -/

open TDLean.Constructive Cx in
/-- `zK 7` (rate of `ζ` near `Re s = 1`, W656), `sig0` (right edge, W655), `l1pK` (Stirling threshold, W652),
  `eB 10`, `bpa` (the budget linearisation, still crude). -/
example : zK 7 = 19 ∧ sig0 = 4 ∧ l1pK = 5 ∧ eB (9 + 1) = 22029 ∧ bpa = 781624377600 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
