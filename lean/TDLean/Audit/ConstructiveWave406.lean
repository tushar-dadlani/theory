/-
  TDLean.Audit.ConstructiveWave406 -- axiom guards for: Constructive ladder -- W406: three circles for the logarithm of a disk of the chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogThree

/-! ### Constructive ladder -- W406: three circles for the logarithm of a disk of the chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.re_add_logs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_add_logs

/-- info: 'TDLean.Constructive.Cx.LogHyp.log_bc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LogHyp.log_bc2

