/-
  TDLean.Audit.ConstructiveWave907 -- axiom guards for: Weil s explicit formula certified at the hat test function, and positive (WArith_real, WArith_in, weil_pos_hat); Move 10, first rung

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPos

/-! ### W907

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp

/-- info: 'TDLean.Constructive.Cx.zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zm

/-- info: 'TDLean.Constructive.Cx.eMh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eMh

/-- info: 'TDLean.Constructive.Cx.ePh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePh

/-- info: 'TDLean.Constructive.Cx.sol_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sol_alg

/-- info: 'TDLean.Constructive.Cx.ex_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ex_r

/-- info: 'TDLean.Constructive.Cx.zz4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zz4

/-- info: 'TDLean.Constructive.Cx.cI_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cI_i

/-- info: 'TDLean.Constructive.Cx.mcI_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mcI_i

/-- info: 'TDLean.Constructive.Cx.tfS_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_zp

/-- info: 'TDLean.Constructive.Cx.tfS_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfS_zm

/-- info: 'TDLean.Constructive.Cx.S1r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S1r

/-- info: 'TDLean.Constructive.Cx.S2r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S2r

/-- info: 'TDLean.Constructive.Cx.pole_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole_real

/-- info: 'TDLean.Constructive.Cx.psRw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psRw

/-- info: 'TDLean.Constructive.Cx.dsum_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_r

/-- info: 'TDLean.Constructive.Cx.w0r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0r

/-- info: 'TDLean.Constructive.Cx.Wr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Wr

/-- info: 'TDLean.Constructive.Cx.WArith_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WArith_real

/-- info: 'TDLean.Constructive.Cx.iva' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iva

/-- info: 'TDLean.Constructive.Cx.iva_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iva_spec

/-- info: 'TDLean.Constructive.Cx.vonM1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vonM1

/-- info: 'TDLean.Constructive.Cx.wP0_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP0_in

/-- info: 'TDLean.Constructive.Cx.prI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prI

/-- info: 'TDLean.Constructive.Cx.pr_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pr_in

/-- info: 'TDLean.Constructive.Cx.eMI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eMI

/-- info: 'TDLean.Constructive.Cx.ePI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePI

/-- info: 'TDLean.Constructive.Cx.eM_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eM_ok

/-- info: 'TDLean.Constructive.Cx.eP_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eP_ok

/-- info: 'TDLean.Constructive.Cx.eM_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eM_in

/-- info: 'TDLean.Constructive.Cx.eP_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eP_in

/-- info: 'TDLean.Constructive.Cx.S1I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S1I

/-- info: 'TDLean.Constructive.Cx.S2I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S2I

/-- info: 'TDLean.Constructive.Cx.S1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S1_in

/-- info: 'TDLean.Constructive.Cx.S2_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.S2_in

/-- info: 'TDLean.Constructive.Cx.w0I' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0I

/-- info: 'TDLean.Constructive.Cx.w0_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0_in

/-- info: 'TDLean.Constructive.Cx.WI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WI

/-- info: 'TDLean.Constructive.Cx.Wr_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Wr_in

/-- info: 'TDLean.Constructive.Cx.wWL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wWL

/-- info: 'TDLean.Constructive.Cx.wWU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wWU

/-- info: 'TDLean.Constructive.Cx.WI_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WI_lo

/-- info: 'TDLean.Constructive.Cx.WI_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WI_hi

/-- info: 'TDLean.Constructive.Cx.WArith_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WArith_in

/-- info: 'TDLean.Constructive.Cx.wWL_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wWL_pos

/-- info: 'TDLean.Constructive.Cx.weil_pos_hat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_pos_hat
