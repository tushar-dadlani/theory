/-
  TDLean.Audit.ConstructiveWave1356 -- axiom guards for: W1356: theta transformation for odd characters.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddT2

/-! ### W1356: theta transformation for odd characters

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mgC_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mgC_bd

/-- info: 'TDLean.Constructive.Cx.mgC_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mgC_dbound

/-- info: 'TDLean.Constructive.Cx.thetaOD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaOD

/-- info: 'TDLean.Constructive.Cx.twd1_term_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twd1_term_alg

/-- info: 'TDLean.Constructive.Cx.twd1_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twd1_fin_alg

/-- info: 'TDLean.Constructive.Cx.twd1_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twd1_char

/-- info: 'TDLean.Constructive.Cx.twD1_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twD1_sum

/-- info: 'TDLean.Constructive.Cx.odd_cls_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odd_cls_alg

/-- info: 'TDLean.Constructive.Cx.odd_pull_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odd_pull_alg

/-- info: 'TDLean.Constructive.Cx.odd_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.odd_fin_alg

/-- info: 'TDLean.Constructive.Cx.theta_oddC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_oddC

/-- info: 'TDLean.Constructive.Cx.chi3_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi3_bd

/-- info: 'TDLean.Constructive.Cx.chi3_gauss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi3_gauss

/-- info: 'TDLean.Constructive.Cx.chi4_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi4_bd

/-- info: 'TDLean.Constructive.Cx.chi4_gauss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi4_gauss

/-- info: 'TDLean.Constructive.Cx.theta_odd_chi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_odd_chi3

/-- info: 'TDLean.Constructive.Cx.theta_odd_chi4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_odd_chi4

