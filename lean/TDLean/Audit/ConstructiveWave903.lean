/-
  TDLean.Audit.ConstructiveWave903 -- axiom guards for: an e^{−y} evaluator without cut-off (pnLo, pnHi); Move 10, stage D

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiNeg

/-! ### W903

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pnP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnP

/-- info: 'TDLean.Constructive.Cx.pnExpLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnExpLo

/-- info: 'TDLean.Constructive.Cx.pnExpHi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnExpHi

/-- info: 'TDLean.Constructive.Cx.pnExpOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnExpOK

/-- info: 'TDLean.Constructive.Cx.pnEnc_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnEnc_spec

/-- info: 'TDLean.Constructive.Cx.pnK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnK

/-- info: 'TDLean.Constructive.Cx.pnInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnInv

/-- info: 'TDLean.Constructive.Cx.pnLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnLo

/-- info: 'TDLean.Constructive.Cx.pnHi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnHi

/-- info: 'TDLean.Constructive.Cx.pnLoOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnLoOK

/-- info: 'TDLean.Constructive.Cx.pnHiOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnHiOK

/-- info: 'TDLean.Constructive.Cx.pnLo_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnLo_spec

/-- info: 'TDLean.Constructive.Cx.pnHi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnHi_spec
