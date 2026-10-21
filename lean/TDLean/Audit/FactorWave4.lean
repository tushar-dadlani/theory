/-
  TDLean.Audit.FactorWave4 -- axiom guards for: Factor wave 4: reflection, integer exponents, positive rationals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Reflection

/-! ### Factor wave 4: reflection, integer exponents, positive rationals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.toNat_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.toNat_split

/-- info: 'TDLean.Factor.toNat_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.toNat_diff

/-- info: 'TDLean.Factor.ZGraph.ext' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.ext

/-- info: 'TDLean.Factor.ZGraph.embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.embed

/-- info: 'TDLean.Factor.ZGraph.embed_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.embed_injective

/-- info: 'TDLean.Factor.ZGraph.embed_extends_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.embed_extends_iff

/-- info: 'TDLean.Factor.ZGraph.reflect_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.reflect_reflect

/-- info: 'TDLean.Factor.ZGraph.reflect_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.reflect_one

/-- info: 'TDLean.Factor.ZGraph.reflect_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.reflect_mul

/-- info: 'TDLean.Factor.ZGraph.reflect_reverses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.reflect_reverses

/-- info: 'TDLean.Factor.ZGraph.reflect_not_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.reflect_not_monotone

/-- info: 'TDLean.Factor.ZGraph.decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.decomp

/-- info: 'TDLean.Factor.ZGraph.disjoint_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.disjoint_parts

/-- info: 'TDLean.Factor.ZGraph.negPart_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.negPart_reflect

/-- info: 'TDLean.Factor.ZGraph.coprime_of_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.coprime_of_disjoint

/-- info: 'TDLean.Factor.ZGraph.evalQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.evalQ

/-- info: 'TDLean.Factor.ZGraph.evalQ_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.evalQ_reflect

/-- info: 'TDLean.Factor.ZGraph.evalQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.evalQ_mul

/-- info: 'TDLean.Factor.ZGraph.evalQEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ZGraph.evalQEquiv

