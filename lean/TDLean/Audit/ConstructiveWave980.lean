/-
  TDLean.Audit.ConstructiveWave980 -- axiom guards for: checker generation 4 on fixed-point integers, with a prime channel (fk_int, fk_prime, fk_all); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiFk

/-! ### W980

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fkDen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDen

/-- info: 'TDLean.Constructive.Cx.fk_den' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_den

/-- info: 'TDLean.Constructive.Cx.fk_denR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_denR

/-- info: 'TDLean.Constructive.Cx.fkDX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDX

/-- info: 'TDLean.Constructive.Cx.fkDY' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDY

/-- info: 'TDLean.Constructive.Cx.fk_sqpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_sqpos

/-- info: 'TDLean.Constructive.Cx.fk_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_hw

/-- info: 'TDLean.Constructive.Cx.fk_hw0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_hw0

/-- info: 'TDLean.Constructive.Cx.fkH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkH

/-- info: 'TDLean.Constructive.Cx.fk_h4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_h4

/-- info: 'TDLean.Constructive.Cx.fk_psy2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_psy2

/-- info: 'TDLean.Constructive.Cx.fk_half2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_half2

/-- info: 'TDLean.Constructive.Cx.fkXs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkXs

/-- info: 'TDLean.Constructive.Cx.fk_xs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_xs

/-- info: 'TDLean.Constructive.Cx.fkWh0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWh0

/-- info: 'TDLean.Constructive.Cx.fkYs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkYs

/-- info: 'TDLean.Constructive.Cx.fk_ys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_ys

/-- info: 'TDLean.Constructive.Cx.fkIs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkIs

/-- info: 'TDLean.Constructive.Cx.fk_is' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_is

/-- info: 'TDLean.Constructive.Cx.fkWt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWt

/-- info: 'TDLean.Constructive.Cx.fkWs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWs

/-- info: 'TDLean.Constructive.Cx.fk_wt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_wt

/-- info: 'TDLean.Constructive.Cx.fk_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_ws

/-- info: 'TDLean.Constructive.Cx.fkPole' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkPole

/-- info: 'TDLean.Constructive.Cx.fk_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_pole

/-- info: 'TDLean.Constructive.Cx.fkOf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkOf

/-- info: 'TDLean.Constructive.Cx.fk_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_of

/-- info: 'TDLean.Constructive.Cx.fk_dnM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_dnM

/-- info: 'TDLean.Constructive.Cx.fk_upM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_upM

/-- info: 'TDLean.Constructive.Cx.fkV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkV

/-- info: 'TDLean.Constructive.Cx.fk_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_V

/-- info: 'TDLean.Constructive.Cx.fk_absarg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_absarg

/-- info: 'TDLean.Constructive.Cx.fk_trig0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_trig0

/-- info: 'TDLean.Constructive.Cx.fk_t0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_t0

/-- info: 'TDLean.Constructive.Cx.fkCq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkCq

/-- info: 'TDLean.Constructive.Cx.fkSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkSq

/-- info: 'TDLean.Constructive.Cx.fk_trig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_trig

/-- info: 'TDLean.Constructive.Cx.fkLn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkLn

/-- info: 'TDLean.Constructive.Cx.fkMLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkMLo

/-- info: 'TDLean.Constructive.Cx.fkq_nn'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkq_nn'

/-- info: 'TDLean.Constructive.Cx.fk_lnq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_lnq

/-- info: 'TDLean.Constructive.Cx.fk_mlo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_mlo

/-- info: 'TDLean.Constructive.Cx.fk_pyLin_resp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_pyLin_resp

/-- info: 'TDLean.Constructive.Cx.fkSlope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkSlope

/-- info: 'TDLean.Constructive.Cx.fkLBc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkLBc

/-- info: 'TDLean.Constructive.Cx.fk_shl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_shl

/-- info: 'TDLean.Constructive.Cx.fk_slope' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_slope

/-- info: 'TDLean.Constructive.Cx.fk_lin0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_lin0

/-- info: 'TDLean.Constructive.Cx.fk_lbc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_lbc

/-- info: 'TDLean.Constructive.Cx.fk_dnn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_dnn

/-- info: 'TDLean.Constructive.Cx.fkD2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkD2

/-- info: 'TDLean.Constructive.Cx.fk_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_prime

/-- info: 'TDLean.Constructive.Cx.FkPar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkPar

/-- info: 'TDLean.Constructive.Cx.fkParOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkParOK

/-- info: 'TDLean.Constructive.Cx.FkBlk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkBlk

/-- info: 'TDLean.Constructive.Cx.fkZp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkZp

/-- info: 'TDLean.Constructive.Cx.fkDl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDl

/-- info: 'TDLean.Constructive.Cx.fkC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkC

/-- info: 'TDLean.Constructive.Cx.fkS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkS

/-- info: 'TDLean.Constructive.Cx.fkVv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkVv

/-- info: 'TDLean.Constructive.Cx.fkAc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkAc

/-- info: 'TDLean.Constructive.Cx.fkBc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkBc

/-- info: 'TDLean.Constructive.Cx.fkWZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkWZ

/-- info: 'TDLean.Constructive.Cx.fkFL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkFL

/-- info: 'TDLean.Constructive.Cx.fkLBI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkLBI

/-- info: 'TDLean.Constructive.Cx.fkPrOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkPrOK

/-- info: 'TDLean.Constructive.Cx.fkChkI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkI

/-- info: 'TDLean.Constructive.Cx.FkEnc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkEnc

/-- info: 'TDLean.Constructive.Cx.fk_ileq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_ileq

/-- info: 'TDLean.Constructive.Cx.fk_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_zp

/-- info: 'TDLean.Constructive.Cx.fk_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_comb

/-- info: 'TDLean.Constructive.Cx.fk_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_int

/-- info: 'TDLean.Constructive.Cx.fkB2OK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkB2OK

/-- info: 'TDLean.Constructive.Cx.fkBlkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkBlkOK

/-- info: 'TDLean.Constructive.Cx.fk_blkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_blkOK

/-- info: 'TDLean.Constructive.Cx.fkLast' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkLast

/-- info: 'TDLean.Constructive.Cx.fkChkL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkL

/-- info: 'TDLean.Constructive.Cx.FkHyp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkHyp

/-- info: 'TDLean.Constructive.Cx.FkGoal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkGoal

/-- info: 'TDLean.Constructive.Cx.fk_chkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chkL

/-- info: 'TDLean.Constructive.Cx.fkChunks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChunks

/-- info: 'TDLean.Constructive.Cx.fkEndB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkEndB

/-- info: 'TDLean.Constructive.Cx.fkChkB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkB

/-- info: 'TDLean.Constructive.Cx.fkChkC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkChkC

/-- info: 'TDLean.Constructive.Cx.fkEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkEnd

/-- info: 'TDLean.Constructive.Cx.fk_chunks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_chunks

/-- info: 'TDLean.Constructive.Cx.fk_covB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_covB

/-- info: 'TDLean.Constructive.Cx.fkDe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fkDe

/-- info: 'TDLean.Constructive.Cx.fk_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_shift

/-- info: 'TDLean.Constructive.Cx.fk_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fk_all
