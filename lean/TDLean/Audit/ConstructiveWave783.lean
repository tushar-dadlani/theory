/-
  TDLean.Audit.ConstructiveWave783 -- axiom guards for: a list as long as the count is the complete list (W783): `N` located zeros of a holomorphic
  function in a rectangle, pairwise apart, and winding count `N` -- then no zero of the rectangle is apart from
  the list (`Cx.no_extra`), every zero is near a listed zero at every precision (`Cx.zero_near`) and is equal to
  one (`Cx.zero_listed`, a finite search with the approximate dichotomy `R.dichQ`; no decision of equality of
  reals), every property that respects equality passes from the list to all zeros (`Cx.zero_prop`), and all
  zeros are simple with one bound (`Cx.simple_unif`, `Cx.simple_all`); for a line function with a certified
  sign sample of deficit `0`: `Cx.LSample.full_listed`, `full_online`, `full_simple`. Tools about one
  rectangle with a known count; no new rectangle is counted

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCountFull

/-! ### W783

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zsExt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsExt

/-- info: 'TDLean.Constructive.Cx.zsExt_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsExt_last

/-- info: 'TDLean.Constructive.Cx.zsExt_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsExt_lt

/-- info: 'TDLean.Constructive.Cx.cf_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cf_three

/-- info: 'TDLean.Constructive.Cx.fin_search' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin_search

/-- info: 'TDLean.Constructive.Cx.no_extra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra

/-- info: 'TDLean.Constructive.Cx.zero_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_near

/-- info: 'TDLean.Constructive.Cx.zero_listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_listed

/-- info: 'TDLean.Constructive.Cx.simple_unif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_unif

/-- info: 'TDLean.Constructive.Cx.simple_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple_all

/-- info: 'TDLean.Constructive.Cx.zero_prop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_prop

/-- info: 'TDLean.Constructive.Cx.LList.full_listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.full_listed

/-- info: 'TDLean.Constructive.Cx.LList.full_simple_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.full_simple_aux

/-- info: 'TDLean.Constructive.Cx.LSample.full_listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.full_listed

/-- info: 'TDLean.Constructive.Cx.LSample.full_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.full_online

/-- info: 'TDLean.Constructive.Cx.LSample.full_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.full_simple
