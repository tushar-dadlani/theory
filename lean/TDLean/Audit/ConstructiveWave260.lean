/-
  TDLean.Audit.ConstructiveWave260 -- axiom guards for: Constructive ladder --
  exact intermediate value theorem for locally non-vanishing functions

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExactIVT

/-- info: 'TDLean.Constructive.Cx.inv_not_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_not_le

/-- info: 'TDLean.Constructive.Cx.sign_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sign_pos

/-- info: 'TDLean.Constructive.Cx.sign_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sign_neg

/-- info: 'TDLean.Constructive.Cx.bstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bstep

/-- info: 'TDLean.Constructive.Cx.biv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.biv

/-- info: 'TDLean.Constructive.Cx.quarter_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_pos

/-- info: 'TDLean.Constructive.Cx.e_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_left

/-- info: 'TDLean.Constructive.Cx.e_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_right

/-- info: 'TDLean.Constructive.Cx.e_len_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_len_left

/-- info: 'TDLean.Constructive.Cx.e_len_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_len_right

/-- info: 'TDLean.Constructive.Cx.e_a0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_a0

/-- info: 'TDLean.Constructive.Cx.e_ay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_ay

/-- info: 'TDLean.Constructive.Cx.ql_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ql_left

/-- info: 'TDLean.Constructive.Cx.ql_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ql_right

/-- info: 'TDLean.Constructive.Cx.ql_len_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ql_len_left

/-- info: 'TDLean.Constructive.Cx.ql_len_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ql_len_right

/-- info: 'TDLean.Constructive.Cx.le_of_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_of_len

/-- info: 'TDLean.Constructive.Cx.bstep_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bstep_spec

/-- info: 'TDLean.Constructive.Cx.biv_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.biv_inv

/-- info: 'TDLean.Constructive.Cx.biv_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.biv_mono

/-- info: 'TDLean.Constructive.Cx.pw34_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw34_succ

/-- info: 'TDLean.Constructive.Cx.e_pw0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_pw0

/-- info: 'TDLean.Constructive.Cx.biv_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.biv_len

/-- info: 'TDLean.Constructive.Cx.nat27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nat27

/-- info: 'TDLean.Constructive.Cx.pw34_3m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw34_3m

/-- info: 'TDLean.Constructive.Cx.qKL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qKL

/-- info: 'TDLean.Constructive.Cx.len_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_mu

/-- info: 'TDLean.Constructive.Cx.absdiff_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absdiff_le

/-- info: 'TDLean.Constructive.Cx.bseq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bseq

/-- info: 'TDLean.Constructive.Cx.exactZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exactZ

/-- info: 'TDLean.Constructive.Cx.one_mul_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_mul_inv

/-- info: 'TDLean.Constructive.Cx.absQ_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absQ_le'

/-- info: 'TDLean.Constructive.Cx.le_add_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_abs

/-- info: 'TDLean.Constructive.Cx.exact_ivt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exact_ivt
