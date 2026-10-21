/-
  TDLean.Audit.FactorWave8 -- axiom guards for: Factor wave 8: the Mertens function and the Mertens-Mobius identity.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Mertens

/-! ### Factor wave 8: the Mertens function and the Mertens-Mobius identity

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.mertens_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mertens_abs

/-- info: 'TDLean.Factor.lsum_remove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.lsum_remove

/-- info: 'TDLean.Factor.lsum_nodup_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.lsum_nodup_eq

/-- info: 'TDLean.Factor.mem_divRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mem_divRange

/-- info: 'TDLean.Factor.dsum_eq_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.dsum_eq_range

/-- info: 'TDLean.Factor.div_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.div_succ

/-- info: 'TDLean.Factor.divisor_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.divisor_swap

/-- info: 'TDLean.Factor.mertens_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.mertens_identity

