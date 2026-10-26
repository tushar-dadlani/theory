/-
  TDLean.Audit.ConstructiveWave487 -- axiom guards for: A6e (Selberg): Moebius inversion of real divisor functions, S(eps) = sum J Y^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMobR
import TDLean.Constructive.CxSdec

/-! ### A6e (Selberg): Moebius inversion of real divisor functions, S(eps) = sum J Y^2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mob_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mob_range

/-- info: 'TDLean.Constructive.Cx.mob_coeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mob_coeff

/-- info: 'TDLean.Constructive.Cx.sumR_fiber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumR_fiber

/-- info: 'TDLean.Constructive.Cx.Jf_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Jf_sum

/-- info: 'TDLean.Constructive.Cx.term_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_J

/-- info: 'TDLean.Constructive.Cx.Spair_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Spair_dec

/-- info: 'TDLean.Constructive.Cx.Seps_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Seps_dec

