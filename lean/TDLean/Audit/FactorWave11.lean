/-
  TDLean.Audit.FactorWave11 -- axiom guards for: Factor wave 11: exponent vectors with no axioms
  (no Classical.choice, no propext, no Quot.sound); equality as data, canonical forms.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureGraph

/-! ### Factor wave 11: axiom-free exponent vectors

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.eqv_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eqv_refl

/-- info: 'TDLean.Factor.Pure.eqv_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eqv_symm

/-- info: 'TDLean.Factor.Pure.eqv_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eqv_trans

/-- info: 'TDLean.Factor.Pure.decNil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decNil

/-- info: 'TDLean.Factor.Pure.decEqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decEqv

/-- info: 'TDLean.Factor.Pure.consN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.consN

/-- info: 'TDLean.Factor.Pure.norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.norm

/-- info: 'TDLean.Factor.Pure.get_consN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_consN

/-- info: 'TDLean.Factor.Pure.get_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_norm

/-- info: 'TDLean.Factor.Pure.eqv_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eqv_norm

/-- info: 'TDLean.Factor.Pure.canon_consN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.canon_consN

/-- info: 'TDLean.Factor.Pure.canon_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.canon_norm

/-- info: 'TDLean.Factor.Pure.canon_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.canon_eq

/-- info: 'TDLean.Factor.Pure.norm_eq_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.norm_eq_of_eqv

/-- info: 'TDLean.Factor.Pure.eqv_of_norm_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eqv_of_norm_eq

/-- info: 'TDLean.Factor.Pure.get_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_mul

/-- info: 'TDLean.Factor.Pure.mul_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mul_respects

/-- info: 'TDLean.Factor.Pure.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mul_comm

/-- info: 'TDLean.Factor.Pure.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mul_assoc

/-- info: 'TDLean.Factor.Pure.one_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.one_mul

/-- info: 'TDLean.Factor.Pure.mul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mul_one

/-- info: 'TDLean.Factor.Pure.get_single_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_single_self

/-- info: 'TDLean.Factor.Pure.get_single_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_single_ne

/-- info: 'TDLean.Factor.Pure.extends_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_refl

/-- info: 'TDLean.Factor.Pure.extends_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_trans

/-- info: 'TDLean.Factor.Pure.extends_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_antisymm

/-- info: 'TDLean.Factor.Pure.extends_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_respects

/-- info: 'TDLean.Factor.Pure.extends_mul_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_mul_left

/-- info: 'TDLean.Factor.Pure.decExtends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.decExtends

/-- info: 'TDLean.Factor.Pure.get_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.get_sub

/-- info: 'TDLean.Factor.Pure.add_sub_of_le'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.add_sub_of_le'

/-- info: 'TDLean.Factor.Pure.extends_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_witness

/-- info: 'TDLean.Factor.Pure.extends_iff_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_iff_witness

/-- info: 'TDLean.Factor.Pure.CertExt.extends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.CertExt.extends

/-- info: 'TDLean.Factor.Pure.CertExt.ofExtends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.CertExt.ofExtends

/-- info: 'TDLean.Factor.Pure.CertExt.comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.CertExt.comp

/-- info: 'TDLean.Factor.Pure.certify' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.certify

/-- info: 'TDLean.Factor.Pure.certify_12_360' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.certify_12_360

/-- info: 'TDLean.Factor.Pure.certify_12_20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.certify_12_20

/-- info: 'TDLean.Factor.Pure.norm_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.norm_example
