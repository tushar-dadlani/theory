/-
  TDLean.Audit.MillenniumBSD21 -- axiom guards for the rank-2 BSD instance `y² = x³ − 1681x`
  (the congruent-number curve for `41`, conductor `53792 = 2⁵ · 41²`, full rational 2-torsion):
  the algebraic rank is `2` (`Millennium/BSD41RankBridge`, classical) and `y² = x³ − 1681x` is a
  global minimal model. The number theory of the complete 2-descent is choice-free on integer
  triples (`Millennium/BSD41DescentCF1`–`CF5`: square classes, the group law, the line identity,
  halving, weighted heights, the descent step and certificate `desc41`; `Millennium/BSD41Descent`:
  the kernel enumeration of the points of weighted height `≤ 29540`; `Millennium/BSD41DescentCF6`:
  2-torsion, the fifteen non-doubles and `algebraic41`, guarded in `MillenniumBSD23`). The
  classical layer is translation: `Millennium/BSD41Curve` (mathlib's point group),
  `Millennium/BSD41Step` (triples ↔ points) and `Millennium/BSD41CurveIndep` (the group theory of
  the independence of `P₁ = (−9, 120)`, `P₂ = (841, 24360)`).
-/
import TDLean.Millennium.BSD41RankBridge

/-! ### The descent, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF41.norm41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.norm41

/-- info: 'TDLean.Millennium.BSD.CF41.sqcls41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.sqcls41

/-- info: 'TDLean.Millennium.BSD.CF41.uclass41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.uclass41

/-- info: 'TDLean.Millennium.BSD.CF41.vclass41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.vclass41

/-- info: 'TDLean.Millennium.BSD.CF41.f41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.f41

/-- info: 'TDLean.Millennium.BSD.CF41.onc_addG41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.onc_addG41

/-- info: 'TDLean.Millennium.BSD.CF41.line0_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.line0_41

/-- info: 'TDLean.Millennium.BSD.CF41.line41_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.line41_41

/-- info: 'TDLean.Millennium.BSD.CF41.sq_sum41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.sq_sum41

/-- info: 'TDLean.Millennium.BSD.CF41.mob41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.mob41

/-- info: 'TDLean.Millennium.BSD.CF41.assoc41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.assoc41

/-- info: 'TDLean.Millennium.BSD.CF41.eGrel41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.eGrel41

/-- info: 'TDLean.Millennium.BSD.CF41.halve41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.halve41

/-- info: 'TDLean.Millennium.BSD.CF41.ht_add41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.ht_add41

/-- info: 'TDLean.Millennium.BSD.CF41.dbl_low41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.dbl_low41

/-- info: 'TDLean.Millennium.BSD.CF41.ht_sp41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.ht_sp41

/-- info: 'TDLean.Millennium.BSD.CF41.drop41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.drop41

/-- info: 'TDLean.Millennium.BSD.CF41.chkB41_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.chkB41_0

/-- info: 'TDLean.Millennium.BSD.CF41.chkB41_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.chkB41_1

/-- info: 'TDLean.Millennium.BSD.CF41.chkB41_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.chkB41_2

/-- info: 'TDLean.Millennium.BSD.CF41.chkB41_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.chkB41_3

/-- info: 'TDLean.Millennium.BSD.CF41.chkF41_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.chkF41_true

/-- info: 'TDLean.Millennium.BSD.CF41.small_pos41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.small_pos41

/-- info: 'TDLean.Millennium.BSD.CF41.small_neg41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.small_neg41

/-- info: 'TDLean.Millennium.BSD.CF41.tstar41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.tstar41

/-- info: 'TDLean.Millennium.BSD.CF41.step41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.step41

/-- info: 'TDLean.Millennium.BSD.CF41.small41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.small41

/-- info: 'TDLean.Millennium.BSD.CF41.desc41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.desc41

/-! ### The translation, independence and the rank, classical -/

/-- info: 'TDLean.Millennium.BSD.Q41.pt_addG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.pt_addG

/-- info: 'TDLean.Millennium.BSD.Q41.good_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.good_desc

/-- info: 'TDLean.Millennium.BSD.Q41.E41_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.E41_good

/-- info: 'TDLean.Millennium.BSD.Q41.no_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.no_half

/-- info: 'TDLean.Millennium.BSD.Q41.P12_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.P12_indep

/-- info: 'TDLean.Millennium.BSD.E41_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E41_rank

/-- info: 'TDLean.Millennium.BSD.W41_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.W41_minimal
