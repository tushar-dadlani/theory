/-
  TDLean.Audit.MillenniumGRH2 -- axiom guards for **GRH for `L(E_3, s)`, counting** (`Millennium/GRHp3Trunc2G`,
  `GRHp3Eval2G`, `GRHp3ModelG`, `GRHp3PolyG`, `GRHp3SymG`, `GRHp3ACountG`): the truncation and the midpoint-rule
  errors for `Re v ≤ 2`, the polynomial model of `Λ_3` on a disc, half-plane tiles, the boundary data of the counting
  rectangle, the first rung (no zero of `Λ(E_3, w)` with `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 1`), and the count to height
  7.3 (`GRHp3BTilesG`, `GRHp3BCountG`): winding number 10, every zero with `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 73/10` on
  `Re w = 1`, all simple.
-/
import TDLean.Millennium.GRHp3ACountG
import TDLean.Millennium.GRHp3BCountG

/-- info: 'TDLean.Millennium.BSD.MCx.IvP3_trunc2G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvP3_trunc2G

/-- info: 'TDLean.Millennium.BSD.MCx.runEG_int2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.runEG_int2

/-- info: 'TDLean.Millennium.BSD.MCx.piece2G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.piece2G

/-- info: 'TDLean.Millennium.BSD.MCx.lam3I2G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3I2G

/-- info: 'TDLean.Millennium.BSD.MCx.TLG_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TLG_factor

/-- info: 'TDLean.Millennium.BSD.MCx.ballsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ballsG

/-- info: 'TDLean.Millennium.BSD.MCx.mom_certG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mom_certG

/-- info: 'TDLean.Millennium.BSD.MCx.tail_boundG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_boundG

/-- info: 'TDLean.Millennium.BSD.MCx.I_modelG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I_modelG

/-- info: 'TDLean.Millennium.BSD.MCx.tabOK_of_rowsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tabOK_of_rowsG

/-- info: 'TDLean.Millennium.BSD.MCx.I_tabG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I_tabG

/-- info: 'TDLean.Millennium.BSD.MCx.I2_tabG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I2_tabG

/-- info: 'TDLean.Millennium.BSD.MCx.lam_modelG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam_modelG

/-- info: 'TDLean.Millennium.BSD.MCx.lam_tileG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam_tileG

/-- info: 'TDLean.Millennium.BSD.MCx.lam_halfG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam_halfG

/-- info: 'TDLean.Millennium.BSD.MCx.FEntG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.FEntG

/-- info: 'TDLean.Millennium.BSD.MCx.F3Line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.F3Line

/-- info: 'TDLean.Millennium.BSD.MCx.FG_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.FG_cj

/-- info: 'TDLean.Millennium.BSD.MCx.FG_rf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.FG_rf

/-- info: 'TDLean.Millennium.BSD.MCx.tile_LDG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tile_LDG

/-- info: 'TDLean.Millennium.BSD.MCx.baseR_LDG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.baseR_LDG

/-- info: 'TDLean.Millennium.BSD.MCx.baseT_LDG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.baseT_LDG

/-- info: 'TDLean.Millennium.BSD.MCx.sideR_negG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sideR_negG

/-- info: 'TDLean.Millennium.BSD.MCx.sideT_negG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sideT_negG

/-- info: 'TDLean.Millennium.BSD.MCx.sideB_negG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sideB_negG

/-- info: 'TDLean.Millennium.BSD.MCx.sideL_posG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sideL_posG

/-- info: 'TDLean.Millennium.BSD.MCx.lmodA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lmodA

/-- info: 'TDLean.Millennium.BSD.MCx.bdA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.bdA

/-- info: 'TDLean.Millennium.BSD.MCx.windA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.windA

/-- info: 'TDLean.Millennium.BSD.MCx.FG_nozeroA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.FG_nozeroA

/-- info: 'TDLean.Millennium.BSD.MCx.E3_nozero_lowG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_nozero_lowG

/-- info: 'TDLean.Millennium.BSD.MCx.lmodB0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lmodB0

/-- info: 'TDLean.Millennium.BSD.MCx.lmodB1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lmodB1

/-- info: 'TDLean.Millennium.BSD.MCx.lmodB2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lmodB2

/-- info: 'TDLean.Millennium.BSD.MCx.bdB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.bdB

/-- info: 'TDLean.Millennium.BSD.MCx.windB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.windB

/-- info: 'TDLean.Millennium.BSD.MCx.cdB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cdB

/-- info: 'TDLean.Millennium.BSD.MCx.RF3_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RF3_eqv

/-- info: 'TDLean.Millennium.BSD.MCx.sampB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sampB

/-- info: 'TDLean.Millennium.BSD.MCx.stB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.stB

/-- info: 'TDLean.Millennium.BSD.MCx.E3_all_listedG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_all_listedG

/-- info: 'TDLean.Millennium.BSD.MCx.E3_all_simpleG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_all_simpleG

/-- info: 'TDLean.Millennium.BSD.MCx.E3_grh_uptoG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_grh_uptoG
