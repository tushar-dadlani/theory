/-
  TDLean.Audit.ConstructiveWave379 -- axiom guards for: Constructive ladder -- W379: pi(N) = Li(N) + O(N exp(-c sqrt log N)), explicit.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPiLi

/-! ### Constructive ladder -- W379: pi(N) = Li(N) + O(N exp(-c sqrt log N)), explicit

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fl_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fl_anti

/-- info: 'TDLean.Constructive.Cx.pi_li_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_li_id

/-- info: 'TDLean.Constructive.Cx.wsum_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_tel

/-- info: 'TDLean.Constructive.Cx.pi_li_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_li_gen

/-- info: 'TDLean.Constructive.Cx.Dt_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dt_low

/-- info: 'TDLean.Constructive.Cx.Dt_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dt_high

/-- info: 'TDLean.Constructive.Cx.pi_li' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_li

/-- info: 'TDLean.Constructive.Cx.pi_li_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_li_sqrt

