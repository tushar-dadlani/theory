/-
  TDLean.Audit.ConstructiveWave419 -- axiom guards for: W419: 1/zeta << T^eps gives a Mertens bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMuPS

/-! ### W419: 1/zeta << T^eps gives a Mertens bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.v_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.v_pow

/-- info: 'TDLean.Constructive.Cx.vroot_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vroot_le

/-- info: 'TDLean.Constructive.Cx.Mμ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Mμ_le

/-- info: 'TDLean.Constructive.Cx.mu_power'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_power'

