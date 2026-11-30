/-
  TDLean.Audit.MillenniumBSD13 -- axiom guards for the choice-free rank-1 descent of `y² = x³ − 25x`
  (Cremona 800) on integer triples `(a, b, d)`, `x = a/d²`, `y = b/d³` (`Millennium/BSD800DescentCF1`–`CF6`):
  normal forms, 2-descent classes, the group law as integer maps with its identities, heights, the
  descent step, the small points, the height chain of `P = (−4, 6)` and the headline `desc800`; and the
  classical translation layer (`Millennium/BSD800Step`) that turns them into `E800_good`.
-/
import TDLean.Millennium.BSD800DescentCF6
import TDLean.Millennium.BSD800Step
import TDLean.Millennium.BSD800Cx

/-! ### The integer descent, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF800.norm800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.norm800

/-- info: 'TDLean.Millennium.BSD.CF800.red_le800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.red_le800

/-- info: 'TDLean.Millennium.BSD.CF800.sq_of_cop800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.sq_of_cop800

/-- info: 'TDLean.Millennium.BSD.CF800.uclass800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.uclass800

/-- info: 'TDLean.Millennium.BSD.CF800.vclass800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.vclass800

/-- info: 'TDLean.Millennium.BSD.CF800.five800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.five800

/-- info: 'TDLean.Millennium.BSD.CF800.onc_dbl800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.onc_dbl800

/-- info: 'TDLean.Millennium.BSD.CF800.onc_tr800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.onc_tr800

/-- info: 'TDLean.Millennium.BSD.CF800.onc_addS1_800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.onc_addS1_800

/-- info: 'TDLean.Millennium.BSD.CF800.eqv_dbl800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.eqv_dbl800

/-- info: 'TDLean.Millennium.BSD.CF800.eqv_addS1_800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.eqv_addS1_800

/-- info: 'TDLean.Millennium.BSD.CF800.mob800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.mob800

/-- info: 'TDLean.Millennium.BSD.CF800.assoc800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.assoc800

/-- info: 'TDLean.Millennium.BSD.CF800.halve800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.halve800

/-- info: 'TDLean.Millennium.BSD.CF800.half_data800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.half_data800

/-- info: 'TDLean.Millennium.BSD.CF800.bd_le800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.bd_le800

/-- info: 'TDLean.Millennium.BSD.CF800.ht_xS800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.ht_xS800

/-- info: 'TDLean.Millennium.BSD.CF800.dbl_low800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.dbl_low800

/-- info: 'TDLean.Millennium.BSD.CF800.b0_small800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.b0_small800

/-- info: 'TDLean.Millennium.BSD.CF800.drop800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.drop800

/-- info: 'TDLean.Millennium.BSD.CF800.tstar800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.tstar800

/-- info: 'TDLean.Millennium.BSD.CF800.chain800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.chain800

/-- info: 'TDLean.Millennium.BSD.CF800.step800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.step800

/-- info: 'TDLean.Millennium.BSD.CF800.small800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.small800

/-- info: 'TDLean.Millennium.BSD.CF800.grow800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.grow800

/-- info: 'TDLean.Millennium.BSD.CF800.P800_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.P800_red

/-- info: 'TDLean.Millennium.BSD.CF800.desc800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.desc800

/-- info: 'TDLean.Millennium.BSD.CF800.algebraic800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF800.algebraic800

/-! ### The classical translation layer -/

/-- info: 'TDLean.Millennium.BSD.E8.exists_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.exists_red

/-- info: 'TDLean.Millennium.BSD.E8.pt_tr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.pt_tr

/-- info: 'TDLean.Millennium.BSD.E8.pt_addS1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.pt_addS1

/-- info: 'TDLean.Millennium.BSD.E8.pt_dbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.pt_dbl

/-- info: 'TDLean.Millennium.BSD.E8.good_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E8.good_red

/-! ### The choice-free headline -/

/-- info: 'TDLean.Millennium.BSD.MCx.BSD_W800_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD_W800_cf
