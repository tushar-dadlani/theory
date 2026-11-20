/-
  TDLean.Audit.ConstructiveWave1102 -- axiom guards for: the one-parameter Weil function is real (qsQ_real); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftR

/-! ### W1102

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qsZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsZ

/-- info: 'TDLean.Constructive.Cx.qs_edge_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_edge_pt

/-- info: 'TDLean.Constructive.Cx.qr_z_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_z_im

/-- info: 'TDLean.Constructive.Cx.qr_z_abs_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_z_abs_im

/-- info: 'TDLean.Constructive.Cx.qr_z_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_z_ap

/-- info: 'TDLean.Constructive.Cx.qr_zc_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_zc_ap

/-- info: 'TDLean.Constructive.Cx.qr_z_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_z_neg

/-- info: 'TDLean.Constructive.Cx.qr_cj_cIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_cIm

/-- info: 'TDLean.Constructive.Cx.qr_cj_cI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_cI

/-- info: 'TDLean.Constructive.Cx.qr_cj_ncI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_ncI

/-- info: 'TDLean.Constructive.Cx.qr_cj_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_exp

/-- info: 'TDLean.Constructive.Cx.qr_cj_paE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_paE

/-- info: 'TDLean.Constructive.Cx.qr_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_nn

/-- info: 'TDLean.Constructive.Cx.qr_cj_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_cos

/-- info: 'TDLean.Constructive.Cx.qr_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cancel

/-- info: 'TDLean.Constructive.Cx.qr_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_sub_alg

/-- info: 'TDLean.Constructive.Cx.qr_cj_tfS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_tfS

/-- info: 'TDLean.Constructive.Cx.qr_cj_tfH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_tfH

/-- info: 'TDLean.Constructive.Cx.qr_cj_adW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_adW

/-- info: 'TDLean.Constructive.Cx.qr_xap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_xap

/-- info: 'TDLean.Constructive.Cx.qr_cj_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_cj_split

/-- info: 'TDLean.Constructive.Cx.qr_edge_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_edge_conj

/-- info: 'TDLean.Constructive.Cx.qr_im_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qr_im_alg

/-- info: 'TDLean.Constructive.Cx.qsQ_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsQ_im

/-- info: 'TDLean.Constructive.Cx.qsQ_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsQ_real
