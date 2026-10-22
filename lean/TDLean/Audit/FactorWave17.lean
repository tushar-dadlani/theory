/-
  TDLean.Audit.FactorWave17 -- axiom guards for: Factor wave 17: the bridge from the axiom-free
  core to the quotient layer (propext and Quot.sound enter here; never Classical.choice).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureBridge

/-! ### Factor wave 17: the Pure ↔ FactorGraph bridge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.PureBridge.nextPrime_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.nextPrime_eq

/-- info: 'TDLean.Factor.PureBridge.nthPrime_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.nthPrime_eq

/-- info: 'TDLean.Factor.PureBridge.pure_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.pure_le_iff

/-- info: 'TDLean.Factor.PureBridge.graph_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.graph_le_iff

/-- info: 'TDLean.Factor.PureBridge.exp_toGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.exp_toGraph

/-- info: 'TDLean.Factor.PureBridge.get_toVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.get_toVec

/-- info: 'TDLean.Factor.PureBridge.toGraph_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toGraph_eq_iff

/-- info: 'TDLean.Factor.PureBridge.toGraph_toVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toGraph_toVec

/-- info: 'TDLean.Factor.PureBridge.toVec_toGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toVec_toGraph

/-- info: 'TDLean.Factor.PureBridge.graphEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.graphEquiv

/-- info: 'TDLean.Factor.PureBridge.toGraph_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toGraph_mul

/-- info: 'TDLean.Factor.PureBridge.toGraph_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toGraph_one

/-- info: 'TDLean.Factor.PureBridge.toGraph_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toGraph_single

/-- info: 'TDLean.Factor.PureBridge.extends_toGraph_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.extends_toGraph_iff

/-- info: 'TDLean.Factor.PureBridge.muSym_toGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.muSym_toGraph

/-- info: 'TDLean.Factor.PureBridge.mu_toGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.mu_toGraph

/-- info: 'TDLean.Factor.PureBridge.muNat_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.muNat_eq

/-- info: 'TDLean.Factor.PureBridge.mertens_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.mertens_eq
