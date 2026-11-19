/-
  TDLean.Audit.ConstructiveWave1039 -- axiom guards for: the a-posteriori certificate check for the Li recursion (liCertOK); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiCert

/-! ### W1039

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liG' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liG

/-- info: 'TDLean.Constructive.Cx.qSumN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSumN

/-- info: 'TDLean.Constructive.Cx.qSumN_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSumN_ofQ

/-- info: 'TDLean.Constructive.Cx.qSumN_le_qSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSumN_le_qSum

/-- info: 'TDLean.Constructive.Cx.liBinF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liBinF

/-- info: 'TDLean.Constructive.Cx.liBinF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liBinF_eq

/-- info: 'TDLean.Constructive.Cx.liAllB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAllB

/-- info: 'TDLean.Constructive.Cx.liAllB_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAllB_spec

/-- info: 'TDLean.Constructive.Cx.liSgQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSgQ

/-- info: 'TDLean.Constructive.Cx.liLt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liLt

/-- info: 'TDLean.Constructive.Cx.liLr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liLr

/-- info: 'TDLean.Constructive.Cx.liAt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAt

/-- info: 'TDLean.Constructive.Cx.liAr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liAr

/-- info: 'TDLean.Constructive.Cx.liCT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCT

/-- info: 'TDLean.Constructive.Cx.liCR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCR

/-- info: 'TDLean.Constructive.Cx.liCertOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liCertOK
