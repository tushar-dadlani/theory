/-
  TDLean.Audit.ConstructiveWave979 -- axiom guards for: integer fixed-point interval arithmetic with rounding lemmas proved once (fkq, FkQ); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFixPt

/-! ### W979

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fkq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq

/-- info: 'TDLean.Constructive.Cx.fk_pow_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_pow_pos

/-- info: 'TDLean.Constructive.Cx.fkq_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_le

/-- info: 'TDLean.Constructive.Cx.fkq_le'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_le'

/-- info: 'TDLean.Constructive.Cx.fkq_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_nn

/-- info: 'TDLean.Constructive.Cx.fkq_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_add

/-- info: 'TDLean.Constructive.Cx.fkq_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_mul

/-- info: 'TDLean.Constructive.Cx.fkq_shl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_shl

/-- info: 'TDLean.Constructive.Cx.fkq_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_zero

/-- info: 'TDLean.Constructive.Cx.fkDn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDn

/-- info: 'TDLean.Constructive.Cx.fkUp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkUp

/-- info: 'TDLean.Constructive.Cx.fkq_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_dn

/-- info: 'TDLean.Constructive.Cx.fkq_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_up

/-- info: 'TDLean.Constructive.Cx.fkDn_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDn_nn

/-- info: 'TDLean.Constructive.Cx.fkNn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkNn

/-- info: 'TDLean.Constructive.Cx.fkNn_t' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkNn_t

/-- info: 'TDLean.Constructive.Cx.fkNn_f' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkNn_f

/-- info: 'TDLean.Constructive.Cx.fkM0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkM0

/-- info: 'TDLean.Constructive.Cx.fkM0_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkM0_nn

/-- info: 'TDLean.Constructive.Cx.fk_m0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_m0

/-- info: 'TDLean.Constructive.Cx.fkRc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkRc

/-- info: 'TDLean.Constructive.Cx.fk_rc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_rc

/-- info: 'TDLean.Constructive.Cx.fkPL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkPL

/-- info: 'TDLean.Constructive.Cx.fkPH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkPH

/-- info: 'TDLean.Constructive.Cx.fk_cpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cpos

/-- info: 'TDLean.Constructive.Cx.fk_cneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cneg

/-- info: 'TDLean.Constructive.Cx.fk_plT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_plT

/-- info: 'TDLean.Constructive.Cx.fk_phT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_phT

/-- info: 'TDLean.Constructive.Cx.fk_pl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_pl

/-- info: 'TDLean.Constructive.Cx.fk_ph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_ph

/-- info: 'TDLean.Constructive.Cx.fk_dnR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_dnR

/-- info: 'TDLean.Constructive.Cx.fk_upR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_upR

/-- info: 'TDLean.Constructive.Cx.fk_mulR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_mulR

/-- info: 'TDLean.Constructive.Cx.fk_addR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_addR

/-- info: 'TDLean.Constructive.Cx.fk_negR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_negR

/-- info: 'TDLean.Constructive.Cx.FkQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkQ

/-- info: 'TDLean.Constructive.Cx.fkP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkP

/-- info: 'TDLean.Constructive.Cx.fkZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkZ

/-- info: 'TDLean.Constructive.Cx.fkAdd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkAdd

/-- info: 'TDLean.Constructive.Cx.fkNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkNeg

/-- info: 'TDLean.Constructive.Cx.fk_wk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wk

/-- info: 'TDLean.Constructive.Cx.fk_cg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cg

/-- info: 'TDLean.Constructive.Cx.fk_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_zero

/-- info: 'TDLean.Constructive.Cx.fk_add0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_add0

/-- info: 'TDLean.Constructive.Cx.fk_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_add

/-- info: 'TDLean.Constructive.Cx.fk_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_neg

/-- info: 'TDLean.Constructive.Cx.fkCmP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkCmP

/-- info: 'TDLean.Constructive.Cx.fk_cmP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cmP

/-- info: 'TDLean.Constructive.Cx.fkCm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkCm

/-- info: 'TDLean.Constructive.Cx.fk_cm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cm

/-- info: 'TDLean.Constructive.Cx.fkCmI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkCmI

/-- info: 'TDLean.Constructive.Cx.fk_cmI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_cmI

/-- info: 'TDLean.Constructive.Cx.fkWh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWh

/-- info: 'TDLean.Constructive.Cx.fk_wh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wh

/-- info: 'TDLean.Constructive.Cx.fkMul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkMul

/-- info: 'TDLean.Constructive.Cx.fk_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_mul

/-- info: 'TDLean.Constructive.Cx.fk_sqnn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_sqnn

/-- info: 'TDLean.Constructive.Cx.fkSqL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkSqL

/-- info: 'TDLean.Constructive.Cx.fkMx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkMx

/-- info: 'TDLean.Constructive.Cx.fkSqL_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkSqL_nn

/-- info: 'TDLean.Constructive.Cx.fk_subR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_subR

/-- info: 'TDLean.Constructive.Cx.fk_sqL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_sqL

/-- info: 'TDLean.Constructive.Cx.fk_mx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_mx

/-- info: 'TDLean.Constructive.Cx.fk_sqH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_sqH

/-- info: 'TDLean.Constructive.Cx.fk_wenc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wenc

/-- info: 'TDLean.Constructive.Cx.fk_wid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wid

/-- info: 'TDLean.Constructive.Cx.fkWqL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWqL

/-- info: 'TDLean.Constructive.Cx.fkWqH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWqH

/-- info: 'TDLean.Constructive.Cx.fkW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkW

/-- info: 'TDLean.Constructive.Cx.fkRc_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkRc_nn

/-- info: 'TDLean.Constructive.Cx.fkW_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkW_nn

/-- info: 'TDLean.Constructive.Cx.fk_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_w
