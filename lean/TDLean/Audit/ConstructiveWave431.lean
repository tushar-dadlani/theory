/-
  TDLean.Audit.ConstructiveWave431 -- axiom guards for: W431: a discrete Gronwall inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGronwall

/-! ### W431: a discrete Gronwall inequality

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gron_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gron_alg

/-- info: 'TDLean.Constructive.Cx.gron_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gron_one

/-- info: 'TDLean.Constructive.Cx.gronwall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gronwall

