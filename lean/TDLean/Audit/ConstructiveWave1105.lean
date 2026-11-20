/-
  TDLean.Audit.ConstructiveWave1105 -- axiom guards for: exchange of the u-integral and the line integral for the moments (qf_piece, qf_fub); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftF

/-! ### W1105

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qf_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_q

/-- info: 'TDLean.Constructive.Cx.qf_qR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_qR

/-- info: 'TDLean.Constructive.Cx.qf_abs01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_abs01

/-- info: 'TDLean.Constructive.Cx.qf_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_tri

/-- info: 'TDLean.Constructive.Cx.qf_dz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_dz

/-- info: 'TDLean.Constructive.Cx.qf_ndz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_ndz

/-- info: 'TDLean.Constructive.Cx.qf_pa_dz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_pa_dz

/-- info: 'TDLean.Constructive.Cx.qf_dz_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_dz_norm

/-- info: 'TDLean.Constructive.Cx.qf_cos_lipz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_cos_lipz

/-- info: 'TDLean.Constructive.Cx.qf_zre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_zre

/-- info: 'TDLean.Constructive.Cx.qf_zdiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_zdiff

/-- info: 'TDLean.Constructive.Cx.qfCz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfCz

/-- info: 'TDLean.Constructive.Cx.qf_cosu_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_cosu_locuc

/-- info: 'TDLean.Constructive.Cx.qfC_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfC_loc

/-- info: 'TDLean.Constructive.Cx.qfp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfp

/-- info: 'TDLean.Constructive.Cx.qfKc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfKc

/-- info: 'TDLean.Constructive.Cx.qfp_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfp_bd

/-- info: 'TDLean.Constructive.Cx.qfp_bd1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfp_bd1

/-- info: 'TDLean.Constructive.Cx.qff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qff

/-- info: 'TDLean.Constructive.Cx.qf_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_tpb

/-- info: 'TDLean.Constructive.Cx.qfPL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfPL

/-- info: 'TDLean.Constructive.Cx.qf_p_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_p_pt

/-- info: 'TDLean.Constructive.Cx.qfp_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfp_locuc

/-- info: 'TDLean.Constructive.Cx.qff_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qff_loc

/-- info: 'TDLean.Constructive.Cx.qfu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfu

/-- info: 'TDLean.Constructive.Cx.qf_pcM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_pcM

/-- info: 'TDLean.Constructive.Cx.qf_udiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_udiff

/-- info: 'TDLean.Constructive.Cx.qfF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfF

/-- info: 'TDLean.Constructive.Cx.qfJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfJ

/-- info: 'TDLean.Constructive.Cx.qf_uc2_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_uc2_cos

/-- info: 'TDLean.Constructive.Cx.qf_Gphi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_Gphi_bd

/-- info: 'TDLean.Constructive.Cx.qf_uc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_uc2

/-- info: 'TDLean.Constructive.Cx.qf_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_split

/-- info: 'TDLean.Constructive.Cx.qf_phi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_phi_alg

/-- info: 'TDLean.Constructive.Cx.qf_psi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_psi_alg

/-- info: 'TDLean.Constructive.Cx.qf_diff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_diff_alg

/-- info: 'TDLean.Constructive.Cx.qf_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_one_le

/-- info: 'TDLean.Constructive.Cx.qf_negle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_negle

/-- info: 'TDLean.Constructive.Cx.qf_negle0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_negle0

/-- info: 'TDLean.Constructive.Cx.qf_phi_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_phi_pt

/-- info: 'TDLean.Constructive.Cx.qf_psi_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_psi_pt

/-- info: 'TDLean.Constructive.Cx.qf_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_piece

/-- info: 'TDLean.Constructive.Cx.qf_tsum_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_tsum_pt

/-- info: 'TDLean.Constructive.Cx.qf_fub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_fub
