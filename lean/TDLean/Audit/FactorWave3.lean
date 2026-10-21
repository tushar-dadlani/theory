/-
  TDLean.Audit.FactorWave3 -- axiom guards for: Factor wave 3: evaluation, divisibility, unique factorisation, graphs = positive integers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Evaluation

/-! ### Factor wave 3: evaluation, divisibility, unique factorisation, graphs = positive integers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.prodTo_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.prodTo_split

/-- info: 'TDLean.Factor.prime_dvd_of_dvd_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.prime_dvd_of_dvd_pow

/-- info: 'TDLean.Factor.not_dvd_prodTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.not_dvd_prodTo

/-- info: 'TDLean.Factor.pow_lt_pow_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.pow_lt_pow_of_lt

/-- info: 'TDLean.Factor.exp_le_of_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.exp_le_of_dvd

/-- info: 'TDLean.Factor.FactorGraph.eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval

/-- info: 'TDLean.Factor.FactorGraph.eval_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_eq

/-- info: 'TDLean.Factor.FactorGraph.eval_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_pos

/-- info: 'TDLean.Factor.FactorGraph.eval_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_one

/-- info: 'TDLean.Factor.FactorGraph.eval_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_mul

/-- info: 'TDLean.Factor.FactorGraph.eval_primorial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_primorial

/-- info: 'TDLean.Factor.FactorGraph.eval_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_split

/-- info: 'TDLean.Factor.FactorGraph.extends_iff_dvd_eval' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.extends_iff_dvd_eval

/-- info: 'TDLean.Factor.FactorGraph.eval_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_injective

/-- info: 'TDLean.Factor.FactorGraph.primeIdx_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.primeIdx_spec

/-- info: 'TDLean.Factor.FactorGraph.ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.ofNat

/-- info: 'TDLean.Factor.FactorGraph.eval_ofNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_ofNat

/-- info: 'TDLean.Factor.FactorGraph.evalEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.evalEquiv

