/-
  TDLean.Audit.ConstructiveWave613 -- axiom guards for: The integral of log|zeta| is O(log T) with one constant (W613).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogBd

/-! ### The integral of log|zeta| is O(log T) with one constant (W613)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.lg2N_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg2N_add

/-- info: 'TDLean.Constructive.Cx.lg_zUB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zUB

/-- info: 'TDLean.Constructive.Cx.lg_zLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zLB

/-- info: 'TDLean.Constructive.Cx.zeta_logint_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_log

