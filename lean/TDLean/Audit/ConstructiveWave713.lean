/-
  TDLean.Audit.ConstructiveWave713 -- axiom guards for: Selberg phase H5d, the balance conditions and the count (W713).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelFin3

/-! ### W713

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sfr_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_le

/-- info: 'TDLean.Constructive.Cx.sfr_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_mul

/-- info: 'TDLean.Constructive.Cx.sfr_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_add

/-- info: 'TDLean.Constructive.Cx.sfr_mq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_mq

/-- info: 'TDLean.Constructive.Cx.sfr_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_inv

/-- info: 'TDLean.Constructive.Cx.sfr_q2i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_q2i

/-- info: 'TDLean.Constructive.Cx.sfr_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_nn

/-- info: 'TDLean.Constructive.Cx.sfr_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_ge

/-- info: 'TDLean.Constructive.Cx.q2E_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E_alg

/-- info: 'TDLean.Constructive.Cx.q2E_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E_tail

/-- info: 'TDLean.Constructive.Cx.q2E_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2E_rat

/-- info: 'TDLean.Constructive.Cx.sfr_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sfr_pos

/-- info: 'TDLean.Constructive.Cx.lo_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo_eqv

/-- info: 'TDLean.Constructive.Cx.bal1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bal1

/-- info: 'TDLean.Constructive.Cx.sel_tau_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_tau_le

/-- info: 'TDLean.Constructive.Cx.bal3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bal3

/-- info: 'TDLean.Constructive.Cx.bal_eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bal_eta

/-- info: 'TDLean.Constructive.Cx.bal4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bal4

/-- info: 'TDLean.Constructive.Cx.bal2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bal2

/-- info: 'TDLean.Constructive.Cx.sel_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_read

/-- info: 'TDLean.Constructive.Cx.sel_exp_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sel_exp_ge

/-- info: 'TDLean.Constructive.Cx.selberg_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_count
