/-
  TDLean.Audit.ConstructiveWave930 -- axiom guards for: the Weil Gram certificate on span{hat, hat(x−½), hat(x−1)} with its meaning (weil_gram3_strict, weil_gram3_meaning); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilGram3

/-! ### W930

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.g3Lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3Lo

/-- info: 'TDLean.Constructive.Cx.g3Hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3Hi

/-- info: 'TDLean.Constructive.Cx.g3K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3K

/-- info: 'TDLean.Constructive.Cx.g3Rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3Rho

/-- info: 'TDLean.Constructive.Cx.g3m' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3m

/-- info: 'TDLean.Constructive.Cx.gWh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWh

/-- info: 'TDLean.Constructive.Cx.gZ0m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gZ0m

/-- info: 'TDLean.Constructive.Cx.gram3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gram3

/-- info: 'TDLean.Constructive.Cx.g3shift_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3shift_lo

/-- info: 'TDLean.Constructive.Cx.g3shift_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3shift_hi

/-- info: 'TDLean.Constructive.Cx.g3_l0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_l0

/-- info: 'TDLean.Constructive.Cx.g3_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_h0

/-- info: 'TDLean.Constructive.Cx.g3_lh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_lh

/-- info: 'TDLean.Constructive.Cx.g3_hh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_hh

/-- info: 'TDLean.Constructive.Cx.g3_b0l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_b0l

/-- info: 'TDLean.Constructive.Cx.g3_b0h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_b0h

/-- info: 'TDLean.Constructive.Cx.g3_bhl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_bhl

/-- info: 'TDLean.Constructive.Cx.g3_bhh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_bhh

/-- info: 'TDLean.Constructive.Cx.g3_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_box

/-- info: 'TDLean.Constructive.Cx.g3_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_cert

/-- info: 'TDLean.Constructive.Cx.weil_gram3_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram3_shift

/-- info: 'TDLean.Constructive.Cx.qG3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG3

/-- info: 'TDLean.Constructive.Cx.g3_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g3_qf

/-- info: 'TDLean.Constructive.Cx.weil_gram3_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram3_strict

/-- info: 'TDLean.Constructive.Cx.admF3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.admF3

/-- info: 'TDLean.Constructive.Cx.gWArith_SH'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_SH'

/-- info: 'TDLean.Constructive.Cx.qG3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qG3_alg

/-- info: 'TDLean.Constructive.Cx.gWArith_F3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_F3

/-- info: 'TDLean.Constructive.Cx.weil_gram3_meaning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram3_meaning
