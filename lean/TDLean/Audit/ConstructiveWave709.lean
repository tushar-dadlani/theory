/-
  TDLean.Audit.ConstructiveWave709 -- axiom guards for: Selberg phase H4b, the count wired to the closed bounds (W709).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelInst

/-! ### W709

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q2E_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E_mono

/-- info: 'TDLean.Constructive.Cx.tauG_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tauG_eq

/-- info: 'TDLean.Constructive.Cx.invSucc_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc_mul_le

/-- info: 'TDLean.Constructive.Cx.SbE_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SbE_nn

/-- info: 'TDLean.Constructive.Cx.selBb_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selBb_nn

/-- info: 'TDLean.Constructive.Cx.blkU_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blkU_nn

/-- info: 'TDLean.Constructive.Cx.blkV_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blkV_nn

/-- info: 'TDLean.Constructive.Cx.sgT0_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgT0_nn

/-- info: 'TDLean.Constructive.Cx.mq_sym_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_sym_le

/-- info: 'TDLean.Constructive.Cx.alg_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c1

/-- info: 'TDLean.Constructive.Cx.alg_c2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c2

/-- info: 'TDLean.Constructive.Cx.alg_c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c3

/-- info: 'TDLean.Constructive.Cx.alg_c4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c4

/-- info: 'TDLean.Constructive.Cx.alg_c5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c5

/-- info: 'TDLean.Constructive.Cx.alg_c6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_c6

/-- info: 'TDLean.Constructive.Cx.selberg_wired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_wired
