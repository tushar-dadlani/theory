/-
  TDLean.Audit.ConstructiveWave712 -- axiom guards for: Selberg phase H5c, the mean squares on the schedule (W712).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelFin2

/-! ### W712

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cSq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cSq_eq

/-- info: 'TDLean.Constructive.Cx.cSN_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cSN_pos

/-- info: 'TDLean.Constructive.Cx.SbE_leN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SbE_leN

/-- info: 'TDLean.Constructive.Cx.mq_le_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_le_inv

/-- info: 'TDLean.Constructive.Cx.mq_inv_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_inv_mono

/-- info: 'TDLean.Constructive.Cx.sch_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_sqrt

/-- info: 'TDLean.Constructive.Cx.sch_Bb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_Bb

/-- info: 'TDLean.Constructive.Cx.sch_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_E

/-- info: 'TDLean.Constructive.Cx.sch_N1_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_N1_bits

/-- info: 'TDLean.Constructive.Cx.sch_bits_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_bits_le

/-- info: 'TDLean.Constructive.Cx.sch_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_L

/-- info: 'TDLean.Constructive.Cx.blkU_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blkU_le

/-- info: 'TDLean.Constructive.Cx.blkV_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blkV_le

/-- info: 'TDLean.Constructive.Cx.thUB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thUB_le

/-- info: 'TDLean.Constructive.Cx.eppB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eppB_le

/-- info: 'TDLean.Constructive.Cx.thVB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thVB_le

/-- info: 'TDLean.Constructive.Cx.pKB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pKB_le

/-- info: 'TDLean.Constructive.Cx.q2B_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2B_le

/-- info: 'TDLean.Constructive.Cx.mq_sum_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_sum_inv

/-- info: 'TDLean.Constructive.Cx.sch_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_m1

/-- info: 'TDLean.Constructive.Cx.sch_U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_U

/-- info: 'TDLean.Constructive.Cx.abs_S0_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_S0_eq

/-- info: 'TDLean.Constructive.Cx.thVB_leN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thVB_leN

/-- info: 'TDLean.Constructive.Cx.lin_TU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_TU

/-- info: 'TDLean.Constructive.Cx.sch_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_V

/-- info: 'TDLean.Constructive.Cx.sch_TU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_TU

/-- info: 'TDLean.Constructive.Cx.sch_TV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_TV

/-- info: 'TDLean.Constructive.Cx.coefG1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefG1

/-- info: 'TDLean.Constructive.Cx.coefG2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefG2

/-- info: 'TDLean.Constructive.Cx.coefG3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefG3

/-- info: 'TDLean.Constructive.Cx.sch_PK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_PK

/-- info: 'TDLean.Constructive.Cx.mq_inv_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_inv_le

/-- info: 'TDLean.Constructive.Cx.sch_Q2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sch_Q2
