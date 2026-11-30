/-
  TDLean.Audit.MillenniumBSD14 -- axiom guards for the rank-2 BSD instance `y² = x³ − 17x`
  (conductor `9248 = 2⁵ · 17²`): the algebraic rank is `2` (`Millennium/BSD17RankBridge`,
  classical), from the descent step (`Millennium/BSD17Step`: first descent map `x mod ℚ*²`, second
  descent map `x − √17 mod ℚ(√17)*²` via `Millennium/BSD17Quad`), the heights
  (`Millennium/BSD17Height`) and the kernel enumeration of the small points
  (`Millennium/BSD17Descent`, choice-free).
-/
import TDLean.Millennium.BSD17RankBridge

/-! ### Small points, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF17.chkAll_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF17.chkAll_true

/-- info: 'TDLean.Millennium.BSD.CF17.small_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF17.small_pos

/-- info: 'TDLean.Millennium.BSD.CF17.small_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF17.small_neg

/-! ### The descent and the rank, classical -/

/-- info: 'TDLean.Millennium.BSD.Q17.halve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.halve

/-- info: 'TDLean.Millennium.BSD.Q17.uclass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.uclass

/-- info: 'TDLean.Millennium.BSD.Q17.wclass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.wclass

/-- info: 'TDLean.Millennium.BSD.Q17.third_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.third_sq

/-- info: 'TDLean.Millennium.BSD.Q17.zclass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.zclass

/-- info: 'TDLean.Millennium.BSD.Q17.ht_dbl_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.ht_dbl_ge

/-- info: 'TDLean.Millennium.BSD.Q17.ht_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.ht_add_le

/-- info: 'TDLean.Millennium.BSD.Q17.good_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.good_small

/-- info: 'TDLean.Millennium.BSD.Q17.good_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.good_step

/-- info: 'TDLean.Millennium.BSD.Q17.E17_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.E17_good

/-- info: 'TDLean.Millennium.BSD.Q17.P12_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q17.P12_indep

/-- info: 'TDLean.Millennium.BSD.E17_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E17_rank

/-- info: 'TDLean.Millennium.BSD.W17_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.W17_minimal
