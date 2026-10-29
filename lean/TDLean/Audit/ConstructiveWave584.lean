/-
  TDLean.Audit.ConstructiveWave584 -- axiom guards for: Constructive W584: the Riemann hypothesis up to height 200.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCount200
import TDLean.Constructive.CxRH200
import TDLean.Constructive.CxZeroList200

/-! ### Constructive W584: the Riemann hypothesis up to height 200

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.low200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low200

/-- info: 'TDLean.Constructive.Cx.arg200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg200

/-- info: 'TDLean.Constructive.Cx.count_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_200

/-- info: 'TDLean.Constructive.Cx.zeros_new_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_new_200

/-- info: 'TDLean.Constructive.Cx.key200' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.key200

/-- info: 'TDLean.Constructive.Cx.hap200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hap200

/-- info: 'TDLean.Constructive.Cx.no_extra_zero200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zero200

/-- info: 'TDLean.Constructive.Cx.rh_upto_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_200

/-- info: 'TDLean.Constructive.Cx.simple_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_200

