/-
  TDLean.Audit.ConstructiveWave708 -- axiom guards for: Selberg phase H4a, the decision grid (W708).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelGrid

/-! ### W708

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sumR_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumR_nn

/-- info: 'TDLean.Constructive.Cx.BkE_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BkE_nn

/-- info: 'TDLean.Constructive.Cx.le_natSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_natSum

/-- info: 'TDLean.Constructive.Cx.step_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.step_small

/-- info: 'TDLean.Constructive.Cx.g_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_pos

/-- info: 'TDLean.Constructive.Cx.g_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_le

/-- info: 'TDLean.Constructive.Cx.g_iota' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_iota

/-- info: 'TDLean.Constructive.Cx.g_hq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_hq

/-- info: 'TDLean.Constructive.Cx.g_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_len

/-- info: 'TDLean.Constructive.Cx.g_tm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_tm

/-- info: 'TDLean.Constructive.Cx.g_tend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_tend

/-- info: 'TDLean.Constructive.Cx.mq_inv_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_inv_le_one

/-- info: 'TDLean.Constructive.Cx.g_mδ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_mδ

/-- info: 'TDLean.Constructive.Cx.g_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_nn

/-- info: 'TDLean.Constructive.Cx.g_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_top

/-- info: 'TDLean.Constructive.Cx.g_Lm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_Lm

/-- info: 'TDLean.Constructive.Cx.g_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_m2

/-- info: 'TDLean.Constructive.Cx.g_Kδ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_Kδ

/-- info: 'TDLean.Constructive.Cx.g_mesh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g_mesh
