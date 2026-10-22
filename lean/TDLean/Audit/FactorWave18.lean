/-
  TDLean.Audit.FactorWave18 -- axiom guards for: Factor wave 18: the bridge from the axiom-free
  rationals to the ZGraph layer (propext and Quot.sound enter here; never Classical.choice).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureRatBridge

/-! ### Factor wave 18: the Pure.ZVec ↔ ZGraph bridge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.PureBridge.exp_toZGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.exp_toZGraph

/-- info: 'TDLean.Factor.PureBridge.get_toZVec_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.get_toZVec_pos

/-- info: 'TDLean.Factor.PureBridge.get_toZVec_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.get_toZVec_neg

/-- info: 'TDLean.Factor.PureBridge.toZGraph_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_eq_iff

/-- info: 'TDLean.Factor.PureBridge.toZGraph_toZVec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_toZVec

/-- info: 'TDLean.Factor.PureBridge.toZVec_toZGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZVec_toZGraph

/-- info: 'TDLean.Factor.PureBridge.zcanon_canon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.zcanon_canon

/-- info: 'TDLean.Factor.PureBridge.canon_of_zcanon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.canon_of_zcanon

/-- info: 'TDLean.Factor.PureBridge.zgraphEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.zgraphEquiv

/-- info: 'TDLean.Factor.PureBridge.toZGraph_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_mul

/-- info: 'TDLean.Factor.PureBridge.toZGraph_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_one

/-- info: 'TDLean.Factor.PureBridge.toZGraph_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_reflect

/-- info: 'TDLean.Factor.PureBridge.toZGraph_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.toZGraph_embed

/-- info: 'TDLean.Factor.PureBridge.zextends_toZGraph_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.zextends_toZGraph_iff

/-- info: 'TDLean.Factor.PureBridge.posPart_toZGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.posPart_toZGraph

/-- info: 'TDLean.Factor.PureBridge.negPart_toZGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.negPart_toZGraph

/-- info: 'TDLean.Factor.PureBridge.evalQ_toZGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.PureBridge.evalQ_toZGraph
