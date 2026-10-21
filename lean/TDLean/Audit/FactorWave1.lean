/-
  TDLean.Audit.FactorWave1 -- axiom guards for: Factor wave 1: graphs, certified extensions, stages, colimit, primorial ladder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Graph

/-! ### Factor wave 1: graphs, certified extensions, stages, colimit, primorial ladder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.FactorGraph.ext' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.ext

/-- info: 'TDLean.Factor.FactorGraph.bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.bounded

/-- info: 'TDLean.Factor.FactorGraph.exp_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.exp_mul

/-- info: 'TDLean.Factor.FactorGraph.extends_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_refl

/-- info: 'TDLean.Factor.FactorGraph.extends_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_trans

/-- info: 'TDLean.Factor.FactorGraph.extends_antisymm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_antisymm

/-- info: 'TDLean.Factor.FactorGraph.extends_mul_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_mul_left

/-- info: 'TDLean.Factor.FactorGraph.extends_iff_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_iff_dvd

/-- info: 'TDLean.Factor.FactorGraph.extends_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_mul

/-- info: 'TDLean.Factor.FactorGraph.extendBy_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extendBy_comp

/-- info: 'TDLean.Factor.FactorGraph.incl_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.incl_injective

/-- info: 'TDLean.Factor.FactorGraph.incl_transition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.incl_transition

/-- info: 'TDLean.Factor.FactorGraph.covering' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.covering

/-- info: 'TDLean.Factor.FactorGraph.exp_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.exp_restrict

/-- info: 'TDLean.Factor.FactorGraph.restrict_incl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.restrict_incl

/-- info: 'TDLean.Factor.FactorGraph.restrict_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.restrict_agree

/-- info: 'TDLean.Factor.FactorGraph.restrict_not_inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.restrict_not_inverse

/-- info: 'TDLean.Factor.FactorGraph.restrictHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.restrictHom

/-- info: 'TDLean.Factor.FactorGraph.restrict_compat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.restrict_compat

/-- info: 'TDLean.Factor.FactorGraph.colimLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.colimLift

/-- info: 'TDLean.Factor.FactorGraph.colimLift_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.colimLift_spec

/-- info: 'TDLean.Factor.FactorGraph.colimLift_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.colimLift_unique

/-- info: 'TDLean.Factor.FactorGraph.sq_not_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.sq_not_closed

/-- info: 'TDLean.Factor.FactorGraph.sq_covering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.sq_covering

/-- info: 'TDLean.Factor.FactorGraph.primorial_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.primorial_zero

/-- info: 'TDLean.Factor.FactorGraph.primorial_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.primorial_succ

/-- info: 'TDLean.Factor.FactorGraph.primorial_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.primorial_extends

/-- info: 'TDLean.Factor.FactorGraph.primorial_stage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.primorial_stage

/-- info: 'TDLean.Factor.FactorGraph.toProj_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.toProj_injective

/-- info: 'TDLean.Factor.FactorGraph.allOnes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.allOnes

/-- info: 'TDLean.Factor.FactorGraph.allOnes_not_graph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.allOnes_not_graph

