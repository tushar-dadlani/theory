/-
  TDLean.Audit.ConstructiveWave1117 -- axiom guards for: the local identity for the Laplace transform at rational points (qq_ident); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftI

/-! ### W1117

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qqδ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qqδ

/-- info: 'TDLean.Constructive.Cx.qq_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_step

/-- info: 'TDLean.Constructive.Cx.qq_b_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_b_nonneg

/-- info: 'TDLean.Constructive.Cx.qq_bern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_bern

/-- info: 'TDLean.Constructive.Cx.qq_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_mono

/-- info: 'TDLean.Constructive.Cx.qq_kb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_kb

/-- info: 'TDLean.Constructive.Cx.qq_le_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_le_inv

/-- info: 'TDLean.Constructive.Cx.qq_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_small

/-- info: 'TDLean.Constructive.Cx.qq_z3pw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_z3pw

/-- info: 'TDLean.Constructive.Cx.qq_nsq3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_nsq3

/-- info: 'TDLean.Constructive.Cx.qq_rn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_rn

/-- info: 'TDLean.Constructive.Cx.qq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_alg

/-- info: 'TDLean.Constructive.Cx.qq_ns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_ns

/-- info: 'TDLean.Constructive.Cx.qq_nci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_nci

/-- info: 'TDLean.Constructive.Cx.qq_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qq_ident
