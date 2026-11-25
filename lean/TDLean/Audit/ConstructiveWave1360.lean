/-
  TDLean.Audit.ConstructiveWave1360 -- axiom guards for: W1360: half-line integrands of the weighted twisted theta series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddM2

/-! ### W1360: half-line integrands of the weighted twisted theta series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.owexp_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.owexp_bound

/-- info: 'TDLean.Constructive.Cx.hTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hTo

/-- info: 'TDLean.Constructive.Cx.hKo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hKo

/-- info: 'TDLean.Constructive.Cx.hTo_rpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hTo_rpb

/-- info: 'TDLean.Constructive.Cx.hToω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hToω

/-- info: 'TDLean.Constructive.Cx.hTo_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hTo_locuc

/-- info: 'TDLean.Constructive.Cx.Hvo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hvo

/-- info: 'TDLean.Constructive.Cx.Hvo_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hvo_locuc

/-- info: 'TDLean.Constructive.Cx.Hvo_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hvo_rdecay

/-- info: 'TDLean.Constructive.Cx.Ivo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ivo

/-- info: 'TDLean.Constructive.Cx.Ivo_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ivo_congr

