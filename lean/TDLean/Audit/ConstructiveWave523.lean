/-
  TDLean.Audit.ConstructiveWave523 -- axiom guards for: UCI functions are bounded; parallelogram inequality under a weight.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUciBd

/-! ### UCI functions are bounded; parallelogram inequality under a weight

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uci_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_bounded

/-- info: 'TDLean.Constructive.Cx.uci_mulB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_mulB

/-- info: 'TDLean.Constructive.Cx.intI_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_nonneg

/-- info: 'TDLean.Constructive.Cx.para_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.para_int

