/-
  TDLean.Audit.ConstructiveWave392 -- axiom guards for: Constructive ladder -- W392: step 1, |(s-1)zeta| >= 1/(K0 + kCov(T)) on Re s >= sigma_L', |Im s| <= T.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaCover

/-! ### Constructive ladder -- W392: step 1, |(s-1)zeta| >= 1/(K0 + kCov(T)) on Re s >= sigma_L', |Im s| <= T

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta1_conj_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_conj_norm

/-- info: 'TDLean.Constructive.Cx.upper_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upper_half

/-- info: 'TDLean.Constructive.Cx.lower_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lower_half

/-- info: 'TDLean.Constructive.Cx.zeta_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_cover

