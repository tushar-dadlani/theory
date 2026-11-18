/-
  TDLean.Audit.ConstructiveWave921 -- axiom guards for: the Weil Gram certificate on span{hat, hat(x−1)} (weil_gram2, weil_gram2_pd); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilGram2

/-! ### W921

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.g2Lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Lo

/-- info: 'TDLean.Constructive.Cx.g2Hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Hi

/-- info: 'TDLean.Constructive.Cx.g2K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2K

/-- info: 'TDLean.Constructive.Cx.g2Rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Rho

/-- info: 'TDLean.Constructive.Cx.gW0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gW0

/-- info: 'TDLean.Constructive.Cx.gW1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gW1

/-- info: 'TDLean.Constructive.Cx.gram2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gram2

/-- info: 'TDLean.Constructive.Cx.g2_l0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_l0

/-- info: 'TDLean.Constructive.Cx.g2_h0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_h0

/-- info: 'TDLean.Constructive.Cx.g2_l1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_l1

/-- info: 'TDLean.Constructive.Cx.g2_h1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_h1

/-- info: 'TDLean.Constructive.Cx.g2_b0l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_b0l

/-- info: 'TDLean.Constructive.Cx.g2_b0h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_b0h

/-- info: 'TDLean.Constructive.Cx.g2_b1l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_b1l

/-- info: 'TDLean.Constructive.Cx.g2_b1h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_b1h

/-- info: 'TDLean.Constructive.Cx.g2_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_box

/-- info: 'TDLean.Constructive.Cx.g2_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_cert

/-- info: 'TDLean.Constructive.Cx.weil_gram2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2

/-- info: 'TDLean.Constructive.Cx.g2_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_qf

/-- info: 'TDLean.Constructive.Cx.weil_gram2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2'

/-- info: 'TDLean.Constructive.Cx.g2Min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2Min

/-- info: 'TDLean.Constructive.Cx.g2_eig_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g2_eig_chk

/-- info: 'TDLean.Constructive.Cx.weil_gram2_pd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_gram2_pd
