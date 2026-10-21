/-
  TDLean.Audit.FactorWave7 -- axiom guards for: Factor wave 7: Mobius inversion.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.MobiusInv

/-! ### Factor wave 7: Mobius inversion

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.sum_symOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.sum_symOf

/-- info: 'TDLean.Factor.mu_gOf_setAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mu_gOf_setAt

/-- info: 'TDLean.Factor.mobius_graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mobius_graph

/-- info: 'TDLean.Factor.mem_subs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mem_subs

/-- info: 'TDLean.Factor.range_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.range_nodup

/-- info: 'TDLean.Factor.subs_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.subs_nodup

/-- info: 'TDLean.Factor.ofNat_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ofNat_stage

/-- info: 'TDLean.Factor.mem_divList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mem_divList

/-- info: 'TDLean.Factor.divList_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.divList_nodup

/-- info: 'TDLean.Factor.mobius_inversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mobius_inversion

