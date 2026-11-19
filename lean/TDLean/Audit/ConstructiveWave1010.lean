/-
  TDLean.Audit.ConstructiveWave1010 -- axiom guards for: the archimedean part of Weil s functional alone is negative on test functions where the full functional is positive (gwInf, primes_needed3); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPlace

/-! ### W1010

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gwInf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf

/-- info: 'TDLean.Constructive.Cx.gWArith_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_inf

/-- info: 'TDLean.Constructive.Cx.gwInf_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_lin

/-- info: 'TDLean.Constructive.Cx.gwInf_lin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_lin_re

/-- info: 'TDLean.Constructive.Cx.iZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ0

/-- info: 'TDLean.Constructive.Cx.iZH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZH

/-- info: 'TDLean.Constructive.Cx.iZ1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ1

/-- info: 'TDLean.Constructive.Cx.gwInf_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_S0

/-- info: 'TDLean.Constructive.Cx.gwInf_SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_SH

/-- info: 'TDLean.Constructive.Cx.gwInf_S1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_S1

/-- info: 'TDLean.Constructive.Cx.iZ0I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ0I

/-- info: 'TDLean.Constructive.Cx.iZHI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZHI

/-- info: 'TDLean.Constructive.Cx.iZ1I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ1I

/-- info: 'TDLean.Constructive.Cx.iZ0_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ0_in

/-- info: 'TDLean.Constructive.Cx.iZH_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZH_in

/-- info: 'TDLean.Constructive.Cx.iZ1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iZ1_in

/-- info: 'TDLean.Constructive.Cx.qI3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qI3

/-- info: 'TDLean.Constructive.Cx.gwInf_F3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_F3

/-- info: 'TDLean.Constructive.Cx.qI3I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qI3I

/-- info: 'TDLean.Constructive.Cx.qI3_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qI3_in

/-- info: 'TDLean.Constructive.Cx.inf3_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inf3_re_le

/-- info: 'TDLean.Constructive.Cx.full3_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.full3_re_ge

/-- info: 'TDLean.Constructive.Cx.prime_part_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prime_part_ge

/-- info: 'TDLean.Constructive.Cx.arch3_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch3_hi

/-- info: 'TDLean.Constructive.Cx.arch_neg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_neg3

/-- info: 'TDLean.Constructive.Cx.full3_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.full3_lo

/-- info: 'TDLean.Constructive.Cx.primes_needed3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.primes_needed3

/-- info: 'TDLean.Constructive.Cx.arch3H_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch3H_hi

/-- info: 'TDLean.Constructive.Cx.arch_neg3H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_neg3H

/-- info: 'TDLean.Constructive.Cx.full3H_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.full3H_lo

/-- info: 'TDLean.Constructive.Cx.primes_needed3H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.primes_needed3H
