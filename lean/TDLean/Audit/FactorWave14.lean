/-
  TDLean.Audit.FactorWave14 -- axiom guards for: Factor wave 14: the positive rationals as graphs
  with no axioms (no Classical.choice, no propext, no Quot.sound; no Int, no Rat).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureRat

/-! ### Factor wave 14: axiom-free positive rationals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.sub_eq_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sub_eq_sub

/-- info: 'TDLean.Factor.Pure.sub_add_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sub_add_sym

/-- info: 'TDLean.Factor.Pure.zeqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_refl

/-- info: 'TDLean.Factor.Pure.zeqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_symm

/-- info: 'TDLean.Factor.Pure.zeqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_trans

/-- info: 'TDLean.Factor.Pure.zeqv_iff_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_iff_eqv

/-- info: 'TDLean.Factor.Pure.decZEqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decZEqv

/-- info: 'TDLean.Factor.Pure.zmul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zmul_respects

/-- info: 'TDLean.Factor.Pure.zmul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zmul_comm

/-- info: 'TDLean.Factor.Pure.zmul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zmul_assoc

/-- info: 'TDLean.Factor.Pure.zone_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zone_mul

/-- info: 'TDLean.Factor.Pure.reflect_reflect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reflect_reflect

/-- info: 'TDLean.Factor.Pure.reflect_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reflect_mul

/-- info: 'TDLean.Factor.Pure.reflect_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reflect_respects

/-- info: 'TDLean.Factor.Pure.zmul_reflect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zmul_reflect

/-- info: 'TDLean.Factor.Pure.embed_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.embed_mul

/-- info: 'TDLean.Factor.Pure.embed_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.embed_injective

/-- info: 'TDLean.Factor.Pure.decZExtends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decZExtends

/-- info: 'TDLean.Factor.Pure.embed_extends_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.embed_extends_iff

/-- info: 'TDLean.Factor.Pure.reflect_reverses' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reflect_reverses

/-- info: 'TDLean.Factor.Pure.reflect_not_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reflect_not_monotone

/-- info: 'TDLean.Factor.Pure.reduce_zeqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reduce_zeqv

/-- info: 'TDLean.Factor.Pure.reduce_disjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.reduce_disjoint

/-- info: 'TDLean.Factor.Pure.canon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.canon

/-- info: 'TDLean.Factor.Pure.zeqv_iff_canon' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_iff_canon

/-- info: 'TDLean.Factor.Pure.evalQ_coprime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_coprime

/-- info: 'TDLean.Factor.Pure.zeqv_iff_cross' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeqv_iff_cross

/-- info: 'TDLean.Factor.Pure.evalQ_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_respects

/-- info: 'TDLean.Factor.Pure.evalQ_cross' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_cross

/-- info: 'TDLean.Factor.Pure.evalQ_reflect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_reflect

/-- info: 'TDLean.Factor.Pure.evalQ_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_mul

/-- info: 'TDLean.Factor.Pure.ofFrac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofFrac

/-- info: 'TDLean.Factor.Pure.evalQ_ofFrac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_ofFrac

/-- info: 'TDLean.Factor.Pure.ofFrac_evalQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofFrac_evalQ

/-- info: 'TDLean.Factor.Pure.ofFrac_12_18' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofFrac_12_18

/-- info: 'TDLean.Factor.Pure.evalQ_12_18' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalQ_12_18
