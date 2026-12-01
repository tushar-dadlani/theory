/-
  TDLean.Audit.MillenniumBSD23 -- axiom guards for the algebraic side of rank-2 BSD for
  `E₄₁ : y² = x³ − 1681x`, choice-free on integer triples (`Millennium/BSD41DescentCF6`): the
  generators `P₁ = (−9, 120)`, `P₂ = (841, 24360)`, the 2-torsion classification `tors41`, the
  halving criterion `dbl_sq41`, the fifteen non-doubles `no_half41` (kernel certificate
  `cls_ok41`), the small points `small_cls41`, and the headline `algebraic41` (a conjunct of
  `MCx.BSD_W41_cf`, guarded in `MillenniumBSD22`). The classical translation
  (`Millennium/BSD41Curve`, `BSD41Step`, `BSD41CurveIndep`, `BSD41RankBridge`) is guarded in
  `MillenniumBSD21`.
-/
import TDLean.Millennium.BSD41Cx
import TDLean.Millennium.BSD41RankBridge

/-! ### Integer content, choice-free -/

/-- info: 'TDLean.Millennium.BSD.CF41.gens41' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.gens41

/-- info: 'TDLean.Millennium.BSD.CF41.sA_xe41' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.sA_xe41

/-- info: 'TDLean.Millennium.BSD.CF41.sC_xe41' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.sC_xe41

/-- info: 'TDLean.Millennium.BSD.CF41.tors41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.tors41

/-- info: 'TDLean.Millennium.BSD.CF41.dbl_sq41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.dbl_sq41

/-- info: 'TDLean.Millennium.BSD.CF41.nh_of_ok41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.nh_of_ok41

/-- info: 'TDLean.Millennium.BSD.CF41.cls_ok41' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.cls_ok41

/-- info: 'TDLean.Millennium.BSD.CF41.no_half41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.no_half41

/-- info: 'TDLean.Millennium.BSD.CF41.small_cls41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.small_cls41

/-- info: 'TDLean.Millennium.BSD.CF41.algebraic41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF41.algebraic41

/-! ### Classical translation -/

/-- info: 'TDLean.Millennium.BSD.Q41.tors2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.tors2

/-- info: 'TDLean.Millennium.BSD.Q41.pm_cls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.pm_cls

/-- info: 'TDLean.Millennium.BSD.Q41.nh_ptT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Q41.nh_ptT
