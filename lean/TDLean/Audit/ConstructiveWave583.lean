/-
  TDLean.Audit.ConstructiveWave583 -- axiom guards for: Constructive W583: the Riemann hypothesis up to height 100.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCount100
import TDLean.Constructive.CxRH100
import TDLean.Constructive.CxZeroList100

/-! ### Constructive W583: the Riemann hypothesis up to height 100

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.low100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low100

/-- info: 'TDLean.Constructive.Cx.arg100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg100

/-- info: 'TDLean.Constructive.Cx.count_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_100

/-- info: 'TDLean.Constructive.Cx.zeros_new_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_new_100

/-- info: 'TDLean.Constructive.Cx.key100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.key100

/-- info: 'TDLean.Constructive.Cx.hap100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hap100

/-- info: 'TDLean.Constructive.Cx.no_extra_zero100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zero100

/-- info: 'TDLean.Constructive.Cx.rh_upto_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_100

/-- info: 'TDLean.Constructive.Cx.simple_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_100

