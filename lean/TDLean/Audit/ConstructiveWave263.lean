/-
  TDLean.Audit.ConstructiveWave263 -- axiom guards for: Constructive ladder --
  a large value forces a large coefficient, found by search

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCoefLow

/-- info: 'TDLean.Constructive.Cx.firstIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.firstIdx

/-- info: 'TDLean.Constructive.Cx.firstIdx_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.firstIdx_le

/-- info: 'TDLean.Constructive.Cx.firstIdx_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.firstIdx_spec

/-- info: 'TDLean.Constructive.Cx.ex_of_not_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ex_of_not_all

/-- info: 'TDLean.Constructive.Cx.cIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cIdx

/-- info: 'TDLean.Constructive.Cx.R.fsum_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.fsum_const

/-- info: 'TDLean.Constructive.Cx.cP_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cP_eqv

/-- info: 'TDLean.Constructive.Cx.cK_contra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cK_contra

/-- info: 'TDLean.Constructive.Cx.fsum_le_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fsum_le_const

/-- info: 'TDLean.Constructive.Cx.norm_split_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_split_le

/-- info: 'TDLean.Constructive.Cx.coef_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_low
