/-
  TDLean.Audit.ConstructiveWave823 -- axiom guards for: the two sign cases for ∫ e^{imz}/z⁴ along Im z = 1 (k4_shift, J_pos, J_neg); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxShiftK4

/-! ### W823

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.k4V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4V

/-- info: 'TDLean.Constructive.Cx.phi_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_resp

/-- info: 'TDLean.Constructive.Cx.in_lkD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_lkD

/-- info: 'TDLean.Constructive.Cx.qmul1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmul1

/-- info: 'TDLean.Constructive.Cx.k4R_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4R_ucs

/-- info: 'TDLean.Constructive.Cx.qlt_half_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlt_half_neg

/-- info: 'TDLean.Constructive.Cx.qlt_half_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qlt_half_pos

/-- info: 'TDLean.Constructive.Cx.k4R_rint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4R_rint

/-- info: 'TDLean.Constructive.Cx.k4C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4C

/-- info: 'TDLean.Constructive.Cx.k4_vside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_vside

/-- info: 'TDLean.Constructive.Cx.k4_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_shift

/-- info: 'TDLean.Constructive.Cx.expo_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expo_le2

/-- info: 'TDLean.Constructive.Cx.k_far_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k_far_bd

/-- info: 'TDLean.Constructive.Cx.k4mix_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4mix_le

/-- info: 'TDLean.Constructive.Cx.far_hfar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_hfar

/-- info: 'TDLean.Constructive.Cx.far_hzim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_hzim

/-- info: 'TDLean.Constructive.Cx.far_pt_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_pt_tail

/-- info: 'TDLean.Constructive.Cx.far_pt_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_pt_mid

/-- info: 'TDLean.Constructive.Cx.far_sum_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_sum_eqv

/-- info: 'TDLean.Constructive.Cx.k4_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_far

/-- info: 'TDLean.Constructive.Cx.absQ_ge_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absQ_ge_pos

/-- info: 'TDLean.Constructive.Cx.absQ_ge_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absQ_ge_neg

/-- info: 'TDLean.Constructive.Cx.far_of_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_of_ge

/-- info: 'TDLean.Constructive.Cx.lk_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lk_alg

/-- info: 'TDLean.Constructive.Cx.line_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_alg2

/-- info: 'TDLean.Constructive.Cx.J_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.J_pos

/-- info: 'TDLean.Constructive.Cx.J_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.J_neg
