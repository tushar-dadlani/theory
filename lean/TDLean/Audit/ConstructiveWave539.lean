/-
  TDLean.Audit.ConstructiveWave539 -- axiom guards for: W539: zeta(1/2+it) is its head sum_{n<=N0}(n+1)^{-s} up to O(M/T + 1/M) (Selberg L3b).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaHead

/-! ### W539: zeta(1/2+it) is its head sum_{n<=N0}(n+1)^{-s} up to O(M/T + 1/M) (Selberg L3b)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rpow_sqM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_sqM

/-- info: 'TDLean.Constructive.Cx.zhead_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zhead_err

