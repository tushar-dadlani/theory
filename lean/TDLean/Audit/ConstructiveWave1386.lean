/-
  TDLean.Audit.ConstructiveWave1386 -- axiom guards for: Right edge as a series of integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl18

/-! ### Right edge as a series of integrals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rtsum_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rtsum_alg

/-- info: 'TDLean.Constructive.Cx.rtdiff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rtdiff_alg

/-- info: 'TDLean.Constructive.Cx.rt_interG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rt_interG

/-- info: 'TDLean.Constructive.Cx.rtcomb_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rtcomb_alg

/-- info: 'TDLean.Constructive.Cx.rt_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rt_arith

/-- info: 'TDLean.Constructive.Cx.rt_arithO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rt_arithO

