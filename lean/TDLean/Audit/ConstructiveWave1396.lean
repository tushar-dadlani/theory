/-
  TDLean.Audit.ConstructiveWave1396 -- axiom guards for: W1396: regular primes give a zero-free continuation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeurlingNice

/-! ### W1396: regular primes give a zero-free continuation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zNice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNice

/-- info: 'TDLean.Constructive.Cx.zNice_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNice_low

/-- info: 'TDLean.Constructive.Cx.zNice_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNice_agree

/-- info: 'TDLean.Constructive.Cx.bsys_nice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bsys_nice

