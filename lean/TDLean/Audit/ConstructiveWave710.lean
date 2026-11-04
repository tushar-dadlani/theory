/-
  TDLean.Audit.ConstructiveWave710 -- axiom guards for: Selberg phase H5a, the parameter schedule (W710).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelSched

/-! ### W710

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.schI_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schI_pos

/-- info: 'TDLean.Constructive.Cx.two_pow_sub_one_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_pow_sub_one_add

/-- info: 'TDLean.Constructive.Cx.schT_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schT_succ

/-- info: 'TDLean.Constructive.Cx.schN_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schN_succ

/-- info: 'TDLean.Constructive.Cx.schC0_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schC0_succ

/-- info: 'TDLean.Constructive.Cx.sNT8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sNT8

/-- info: 'TDLean.Constructive.Cx.sNj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sNj

/-- info: 'TDLean.Constructive.Cx.sj_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sj_le

/-- info: 'TDLean.Constructive.Cx.schN0p_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schN0p_eq

/-- info: 'TDLean.Constructive.Cx.sN0m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sN0m

/-- info: 'TDLean.Constructive.Cx.sNTp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sNTp

/-- info: 'TDLean.Constructive.Cx.schS'E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schS'E

/-- info: 'TDLean.Constructive.Cx.schN0_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schN0_ge

/-- info: 'TDLean.Constructive.Cx.strip_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_gap

/-- info: 'TDLean.Constructive.Cx.nat_le4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nat_le4

/-- info: 'TDLean.Constructive.Cx.ln2_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln2_ge

/-- info: 'TDLean.Constructive.Cx.pi_seq_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_seq_bounds

/-- info: 'TDLean.Constructive.Cx.selberg_sched' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_sched
