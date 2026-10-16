/-
  TDLean.Audit.ConstructiveWave20 -- axiom guards for: Constructive ladder -- series; `sin`, `cos`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Trig

/-! ### Constructive ladder -- functions from series; `sin` and `cos`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Series' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Series

/-- info: 'TDLean.Constructive.R.ofSeries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries

/-- info: 'TDLean.Constructive.R.ofSeries_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_respects

/-- info: 'TDLean.Constructive.expSeries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.expSeries

/-- info: 'TDLean.Constructive.cosT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cosT

/-- info: 'TDLean.Constructive.sinT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sinT

/-- info: 'TDLean.Constructive.cos_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cos_tail

/-- info: 'TDLean.Constructive.sin_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sin_tail

/-- info: 'TDLean.Constructive.cos_lip_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cos_lip_tay

/-- info: 'TDLean.Constructive.sin_lip_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sin_lip_tay

/-- info: 'TDLean.Constructive.R.cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos

/-- info: 'TDLean.Constructive.R.sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin

/-- info: 'TDLean.Constructive.R.cos_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_respects

/-- info: 'TDLean.Constructive.R.sin_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_respects

/-- info: 'TDLean.Constructive.R.cos_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_zero

/-- info: 'TDLean.Constructive.R.sin_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_zero

/-- info: 'TDLean.Constructive.tm_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm_neg

/-- info: 'TDLean.Constructive.R.cos_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_neg

/-- info: 'TDLean.Constructive.R.sin_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_neg

/-- info: 'TDLean.Constructive.R.cosN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cosN

/-- info: 'TDLean.Constructive.R.sinN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sinN

/-- info: 'TDLean.Constructive.R.cosN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cosN_eqv

/-- info: 'TDLean.Constructive.R.sinN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sinN_eqv
