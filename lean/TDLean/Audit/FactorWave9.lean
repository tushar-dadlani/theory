/-
  TDLean.Audit.FactorWave9 -- axiom guards for: Factor wave 9: the Euclid loop, with no axioms
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.EuclidLoop

/-! ### Factor wave 9: the Euclid loop

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.EuclidLoop.succ_ne_zero'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.succ_ne_zero'

/-- info: 'TDLean.Factor.EuclidLoop.mul_assoc'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.mul_assoc'

/-- info: 'TDLean.Factor.EuclidLoop.dvd_trans'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.dvd_trans'

/-- info: 'TDLean.Factor.EuclidLoop.le_of_dvd'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.le_of_dvd'

/-- info: 'TDLean.Factor.EuclidLoop.quot_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.quot_unique

/-- info: 'TDLean.Factor.EuclidLoop.not_dvd_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.not_dvd_succ

/-- info: 'TDLean.Factor.EuclidLoop.decDvd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.decDvd

/-- info: 'TDLean.Factor.EuclidLoop.lf_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.lf_spec

/-- info: 'TDLean.Factor.EuclidLoop.prime_of_least' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.prime_of_least

/-- info: 'TDLean.Factor.EuclidLoop.lf_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.lf_prime

/-- info: 'TDLean.Factor.EuclidLoop.fresh_of_dvd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.fresh_of_dvd

/-- info: 'TDLean.Factor.EuclidLoop.stepExt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.stepExt

/-- info: 'TDLean.Factor.EuclidLoop.Stage.extend' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.Stage.extend

/-- info: 'TDLean.Factor.EuclidLoop.prod_extend' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.prod_extend

/-- info: 'TDLean.Factor.EuclidLoop.loop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.loop

/-- info: 'TDLean.Factor.EuclidLoop.loop_primes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.loop_primes

/-- info: 'TDLean.Factor.EuclidLoop.euclid_primes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.euclid_primes

/-- info: 'TDLean.Factor.EuclidLoop.three_from_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.three_from_two

/-- info: 'TDLean.Factor.EuclidLoop.euclid_seven' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.euclid_seven

/-- info: 'TDLean.Factor.EuclidLoop.primeAbove_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.primeAbove_spec

/-- info: 'TDLean.Factor.EuclidLoop.primeAbove_10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.EuclidLoop.primeAbove_10
