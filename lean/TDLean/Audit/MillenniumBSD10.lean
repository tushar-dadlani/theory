/-
  TDLean.Audit.MillenniumBSD10 -- axiom guards for the rank-1 BSD instance `y² = x³ − 25x` (Cremona 800):
  the algebraic rank is `1` (`Millennium/BSD800RankBridge`, classical), from the descent step
  (`Millennium/BSD800Step`), the heights (`Millennium/BSD800Height`) and the kernel enumeration of
  the small points (`Millennium/BSD800Descent`, choice-free).
-/
import TDLean.Millennium.BSD800RankBridge

/-! ### Small points, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF800.chkAll_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.chkAll_true

/-- info: 'TDLean.Millennium.BSD.CF800.small_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.small_pos

/-- info: 'TDLean.Millennium.BSD.CF800.small_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.small_neg

/-! ### The descent and the rank, classical -/

/-- info: 'TDLean.Millennium.BSD.E8.halve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.halve

/-- info: 'TDLean.Millennium.BSD.E8.vclass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.vclass

/-- info: 'TDLean.Millennium.BSD.E8.ht_dbl_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.ht_dbl_ge

/-- info: 'TDLean.Millennium.BSD.E8.ht_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.ht_add_le

/-- info: 'TDLean.Millennium.BSD.E8.good_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.good_small

/-- info: 'TDLean.Millennium.BSD.E8.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.good_step

/-- info: 'TDLean.Millennium.BSD.E8.E800_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.E800_good

/-- info: 'TDLean.Millennium.BSD.E8.P_not_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.P_not_torsion

/-- info: 'TDLean.Millennium.BSD.E800_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E800_rank

/-- info: 'TDLean.Millennium.BSD.W800_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.W800_minimal
