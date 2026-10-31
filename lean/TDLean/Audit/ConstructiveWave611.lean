/-
  TDLean.Audit.ConstructiveWave611 -- axiom guards for: The logarithm on the log scale (W611).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogScale

/-! ### The logarithm on the log scale (W611)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.log_two_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_two_le_one

/-- info: 'TDLean.Constructive.R.log_pow2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_pow2_le

/-- info: 'TDLean.Constructive.R.log_le_lg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_le_lg

/-- info: 'TDLean.Constructive.R.log_invSucc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_invSucc

/-- info: 'TDLean.Constructive.R.neg_log_le_lg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.neg_log_le_lg

/-- info: 'TDLean.Constructive.R.abs_log_le_lg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_log_le_lg

/-- info: 'TDLean.Constructive.lg2N_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg2N_mul

/-- info: 'TDLean.Constructive.lg2N_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg2N_pow

/-- info: 'TDLean.Constructive.lg2N_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg2N_mono

/-- info: 'TDLean.Constructive.Cx.sideUs_bd_lg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_bd_lg

/-- info: 'TDLean.Constructive.Cx.sideUs_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_int_bd

