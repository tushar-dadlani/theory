/-
  TDLean.Audit.ConstructiveWave1335 -- axiom guards for: W1335: twisted Poisson part 1, the twisted double sums S^a_M within 8K of M W_a (twS_close'); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTwP1

/-! ### W1335: twisted Poisson part 1, the twisted double sums S^a_M within 8K of M W_a (twS_close'); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tww' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tww

/-- info: 'TDLean.Constructive.Cx.twd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twd

/-- info: 'TDLean.Constructive.Cx.twS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twS

/-- info: 'TDLean.Constructive.Cx.twd_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twd_dbound

/-- info: 'TDLean.Constructive.Cx.twTail_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twTail_tele

/-- info: 'TDLean.Constructive.Cx.tw_col' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_col

/-- info: 'TDLean.Constructive.Cx.tw_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_row

/-- info: 'TDLean.Constructive.Cx.twS_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twS_succ

/-- info: 'TDLean.Constructive.Cx.twD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twD

/-- info: 'TDLean.Constructive.Cx.twW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twW

/-- info: 'TDLean.Constructive.Cx.twS_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twS_close

/-- info: 'TDLean.Constructive.Cx.twS_close'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twS_close'

