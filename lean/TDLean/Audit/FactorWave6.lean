/-
  TDLean.Audit.FactorWave6 -- axiom guards for: Factor wave 6: the Mobius function through the INF monoid.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Mobius

/-! ### Factor wave 6: the Mobius function through the INF monoid

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.INF.op_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.INF.op_assoc

/-- info: 'TDLean.Factor.INF.op_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.INF.op_comm

/-- info: 'TDLean.Factor.INF.val_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.INF.val_op

/-- info: 'TDLean.Factor.INF.symOf_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.INF.symOf_add

/-- info: 'TDLean.Factor.INF.prodSym_F_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.INF.prodSym_F_iff

/-- info: 'TDLean.Factor.FactorGraph.muSym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.muSym

/-- info: 'TDLean.Factor.FactorGraph.mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu

/-- info: 'TDLean.Factor.FactorGraph.mu_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu_one

/-- info: 'TDLean.Factor.FactorGraph.mu_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu_prime

/-- info: 'TDLean.Factor.FactorGraph.mu_prime_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu_prime_pow

/-- info: 'TDLean.Factor.FactorGraph.mu_mul_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu_mul_disjoint

/-- info: 'TDLean.Factor.FactorGraph.mu_eq_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.mu_eq_zero_iff

/-- info: 'TDLean.Factor.FactorGraph.muNat_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.muNat_mul

/-- info: 'TDLean.Factor.FactorGraph.eval_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.eval_single

/-- info: 'TDLean.Factor.FactorGraph.muNat_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.muNat_one

/-- info: 'TDLean.Factor.FactorGraph.muNat_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.muNat_prime

/-- info: 'TDLean.Factor.FactorGraph.muNat_prime_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.FactorGraph.muNat_prime_pow

