/-
  TDLean.Audit.FactorWave10 -- axiom guards for: Factor wave 10: the bridge from the axiom-free
  Euclid loop to the factor graphs (propext enters here, never Classical.choice).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.EuclidBridge

/-! ### Factor wave 10: the Euclid bridge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.EuclidLoop.isPrime_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.isPrime_iff

/-- info: 'TDLean.Factor.EuclidLoop.least_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.least_unique

/-- info: 'TDLean.Factor.EuclidLoop.ldiv_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.ldiv_least

/-- info: 'TDLean.Factor.EuclidLoop.lf_eq_ldiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.lf_eq_ldiv

/-- info: 'TDLean.Factor.EuclidLoop.step_eq_ldiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.step_eq_ldiv

/-- info: 'TDLean.Factor.EuclidLoop.fact_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.fact_eq

/-- info: 'TDLean.Factor.EuclidLoop.primeAbove_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.primeAbove_eq

/-- info: 'TDLean.Factor.EuclidLoop.stepIdx_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.stepIdx_spec

/-- info: 'TDLean.Factor.EuclidLoop.euclid_idx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.euclid_idx

/-- info: 'TDLean.Factor.EuclidLoop.eval_stageGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.eval_stageGraph

/-- info: 'TDLean.Factor.EuclidLoop.stageGraph_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.stageGraph_extend

/-- info: 'TDLean.Factor.EuclidLoop.stepCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.stepCert

/-- info: 'TDLean.Factor.EuclidLoop.stepCert_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.stepCert_after

/-- info: 'TDLean.Factor.EuclidLoop.fresh_coord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.fresh_coord
