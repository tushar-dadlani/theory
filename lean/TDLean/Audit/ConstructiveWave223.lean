/-
  TDLean.Audit.ConstructiveWave223 -- axiom guards for: Constructive ladder --
  square-root-free estimates off roots

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyLow

/-- info: 'TDLean.Constructive.Cx.pl_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl_lam

/-- info: 'TDLean.Constructive.Cx.pl_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl_fac

/-- info: 'TDLean.Constructive.Cx.pl_fac2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl_fac2

/-- info: 'TDLean.Constructive.Cx.pl_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pl_4

/-- info: 'TDLean.Constructive.Cx.qmul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmul_inv

/-- info: 'TDLean.Constructive.Cx.qinv_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qinv_cancel

/-- info: 'TDLean.Constructive.Cx.qinv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qinv_nonneg

/-- info: 'TDLean.Constructive.Cx.R.le_of_sq_le_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_sq_le_q

/-- info: 'TDLean.Constructive.Cx.cancel_qmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_qmul

/-- info: 'TDLean.Constructive.Cx.ofQ_mulE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_mulE

/-- info: 'TDLean.Constructive.Cx.qmul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmul_pos

/-- info: 'TDLean.Constructive.Cx.dist_circ_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_circ_in

/-- info: 'TDLean.Constructive.Cx.dist_circ_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_circ_out

/-- info: 'TDLean.Constructive.Cx.prodLin_circ_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_circ_low

/-- info: 'TDLean.Constructive.Cx.apart_of_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_of_normSq

/-- info: 'TDLean.Constructive.Cx.invL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invL

/-- info: 'TDLean.Constructive.Cx.invL_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invL_length

/-- info: 'TDLean.Constructive.Cx.invL_forall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invL_forall

/-- info: 'TDLean.Constructive.Cx.prodLin_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_norm

/-- info: 'TDLean.Constructive.Cx.norm_div_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_div_le
