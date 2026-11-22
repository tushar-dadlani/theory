/-
  TDLean.Audit.ConstructiveWave1240 -- axiom guards for: archimedean Toeplitz entries at mesh 1/4 and the negative-definiteness criterion (budq, budG_val, budNeg_of); Move 20 axis B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudTpl

/-! ### W1240

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq

/-- info: 'TDLean.Constructive.Cx.qi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qi

/-- info: 'TDLean.Constructive.Cx.budL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budL

/-- info: 'TDLean.Constructive.Cx.budM2q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budM2q

/-- info: 'TDLean.Constructive.Cx.budM2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budM2

/-- info: 'TDLean.Constructive.Cx.budS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budS

/-- info: 'TDLean.Constructive.Cx.bq_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_nn

/-- info: 'TDLean.Constructive.Cx.budPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budPos

/-- info: 'TDLean.Constructive.Cx.budAbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budAbs

/-- info: 'TDLean.Constructive.Cx.budq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budq

/-- info: 'TDLean.Constructive.Cx.budq_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budq_im

/-- info: 'TDLean.Constructive.Cx.budq_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budq_real

/-- info: 'TDLean.Constructive.Cx.gRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gRow

/-- info: 'TDLean.Constructive.Cx.gQF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQF

/-- info: 'TDLean.Constructive.Cx.gMat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gMat

/-- info: 'TDLean.Constructive.Cx.gwInf_wZm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInf_wZm

/-- info: 'TDLean.Constructive.Cx.gRow_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gRow_val

/-- info: 'TDLean.Constructive.Cx.gQF_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQF_val

/-- info: 'TDLean.Constructive.Cx.budE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budE

/-- info: 'TDLean.Constructive.Cx.budx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budx

/-- info: 'TDLean.Constructive.Cx.budT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budT

/-- info: 'TDLean.Constructive.Cx.colR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.colR

/-- info: 'TDLean.Constructive.Cx.budP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budP

/-- info: 'TDLean.Constructive.Cx.budMx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budMx

/-- info: 'TDLean.Constructive.Cx.budG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budG

/-- info: 'TDLean.Constructive.Cx.budP_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budP_val

/-- info: 'TDLean.Constructive.Cx.budG_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budG_val

/-- info: 'TDLean.Constructive.Cx.lin_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_inner

/-- info: 'TDLean.Constructive.Cx.lin_qf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_qf

/-- info: 'TDLean.Constructive.Cx.idQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idQ

/-- info: 'TDLean.Constructive.Cx.idR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idR

/-- info: 'TDLean.Constructive.Cx.id_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_off

/-- info: 'TDLean.Constructive.Cx.id_off'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_off'

/-- info: 'TDLean.Constructive.Cx.id_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_on

/-- info: 'TDLean.Constructive.Cx.inner_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_zero

/-- info: 'TDLean.Constructive.Cx.qf_shift0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_shift0

/-- info: 'TDLean.Constructive.Cx.range'_gt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.range'_gt

/-- info: 'TDLean.Constructive.Cx.qfC_id'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfC_id'

/-- info: 'TDLean.Constructive.Cx.qfC_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfC_id

/-- info: 'TDLean.Constructive.Cx.bdq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdq

/-- info: 'TDLean.Constructive.Cx.bdq_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdq_add

/-- info: 'TDLean.Constructive.Cx.dq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dq_mul

/-- info: 'TDLean.Constructive.Cx.dq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dq_le

/-- info: 'TDLean.Constructive.Cx.term_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_in

/-- info: 'TDLean.Constructive.Cx.bRowLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bRowLo

/-- info: 'TDLean.Constructive.Cx.bRowHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bRowHi

/-- info: 'TDLean.Constructive.Cx.bqLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bqLo

/-- info: 'TDLean.Constructive.Cx.bqHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bqHi

/-- info: 'TDLean.Constructive.Cx.BoxE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BoxE

/-- info: 'TDLean.Constructive.Cx.dq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dq_zero

/-- info: 'TDLean.Constructive.Cx.add_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.add_in

/-- info: 'TDLean.Constructive.Cx.zero_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_in

/-- info: 'TDLean.Constructive.Cx.bRow_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bRow_in

/-- info: 'TDLean.Constructive.Cx.bq_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bq_in

/-- info: 'TDLean.Constructive.Cx.mdist_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mdist_lt

/-- info: 'TDLean.Constructive.Cx.bL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bL

/-- info: 'TDLean.Constructive.Cx.budT_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budT_box

/-- info: 'TDLean.Constructive.Cx.nLo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nLo

/-- info: 'TDLean.Constructive.Cx.nHi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nHi

/-- info: 'TDLean.Constructive.Cx.budN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budN

/-- info: 'TDLean.Constructive.Cx.bRowOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bRowOK

/-- info: 'TDLean.Constructive.Cx.neg_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_eq

/-- info: 'TDLean.Constructive.Cx.neg_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_in

/-- info: 'TDLean.Constructive.Cx.budMx_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budMx_in

/-- info: 'TDLean.Constructive.Cx.bRow_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bRow_box

/-- info: 'TDLean.Constructive.Cx.bMatP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bMatP

/-- info: 'TDLean.Constructive.Cx.bMat_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bMat_box

/-- info: 'TDLean.Constructive.Cx.neg_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_final

/-- info: 'TDLean.Constructive.Cx.budNeg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.budNeg_of
