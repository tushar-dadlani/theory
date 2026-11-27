/-
  TDLean.Audit.ConstructiveWave1403 -- axiom guards for: W1403: every zero of L(s, chi_5) with |Im s| <= 16.75 is on the critical line, eight in all.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamCount
import TDLean.Constructive.CxLamMom
import TDLean.Constructive.CxLamSym
import TDLean.Constructive.CxLamTab
import TDLean.Constructive.CxLamTiles

/-! ### W1403: every zero of L(s, chi_5) with |Im s| <= 16.75 is on the critical line, eight in all

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tile_LD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tile_LD

/-- info: 'TDLean.Constructive.Cx.baseR_LD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.baseR_LD

/-- info: 'TDLean.Constructive.Cx.baseT_LD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.baseT_LD

/-- info: 'TDLean.Constructive.Cx.LD_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LD_cj

/-- info: 'TDLean.Constructive.Cx.LD_rf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LD_rf

/-- info: 'TDLean.Constructive.Cx.sideR_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideR_pos

/-- info: 'TDLean.Constructive.Cx.sideR_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideR_neg

/-- info: 'TDLean.Constructive.Cx.sideT_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideT_pos

/-- info: 'TDLean.Constructive.Cx.sideT_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideT_neg

/-- info: 'TDLean.Constructive.Cx.sideB_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideB_pos

/-- info: 'TDLean.Constructive.Cx.sideB_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideB_neg

/-- info: 'TDLean.Constructive.Cx.sideL_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideL_pos

/-- info: 'TDLean.Constructive.Cx.sideL_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideL_neg

/-- info: 'TDLean.Constructive.Cx.SideOK_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SideOK_low

/-- info: 'TDLean.Constructive.Cx.low_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_real

/-- info: 'TDLean.Constructive.Cx.bdlow_of_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdlow_of_sides

/-- info: 'TDLean.Constructive.Cx.momSK_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momSK_append

/-- info: 'TDLean.Constructive.Cx.lmRows_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmRows_append

/-- info: 'TDLean.Constructive.Cx.lmRows_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmRows_get

/-- info: 'TDLean.Constructive.Cx.pratCoef_eqT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pratCoef_eqT

/-- info: 'TDLean.Constructive.Cx.tabOK_of_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabOK_of_rows

/-- info: 'TDLean.Constructive.Cx.rowsM0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rowsM0

/-- info: 'TDLean.Constructive.Cx.rowsM1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rowsM1

/-- info: 'TDLean.Constructive.Cx.rowsM2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rowsM2

/-- info: 'TDLean.Constructive.Cx.lmod0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmod0

/-- info: 'TDLean.Constructive.Cx.lmod1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmod1

/-- info: 'TDLean.Constructive.Cx.lmod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lmod2

/-- info: 'TDLean.Constructive.Cx.sB_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sB_ok

/-- info: 'TDLean.Constructive.Cx.sR_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sR_ok

/-- info: 'TDLean.Constructive.Cx.sT_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sT_ok

/-- info: 'TDLean.Constructive.Cx.sL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sL_ok

/-- info: 'TDLean.Constructive.Cx.lam_dloop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_dloop

/-- info: 'TDLean.Constructive.Cx.lam_bdlow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_bdlow

/-- info: 'TDLean.Constructive.Cx.lam_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_count

/-- info: 'TDLean.Constructive.Cx.cdLam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cdLam

/-- info: 'TDLean.Constructive.Cx.sampLam_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sampLam_V

/-- info: 'TDLean.Constructive.Cx.lam5_all_listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_all_listed

/-- info: 'TDLean.Constructive.Cx.lam5_all_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_all_online

/-- info: 'TDLean.Constructive.Cx.lam5_all_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_all_simple

