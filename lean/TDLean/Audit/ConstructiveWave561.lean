/-
  TDLean.Audit.ConstructiveWave561 -- axiom guards for: Selberg F13: the count of zeros conditional on the numerics.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelCond

/-! ### Selberg F13: the count of zeros conditional on the numerics

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lowE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowE

/-- info: 'TDLean.Constructive.Cx.q2E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E

/-- info: 'TDLean.Constructive.Cx.pEw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pEw

/-- info: 'TDLean.Constructive.Cx.div_by' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div_by

/-- info: 'TDLean.Constructive.Cx.selberg_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_cond

