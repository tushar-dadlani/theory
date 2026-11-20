/-
  TDLean.Audit.ConstructiveWave1103 -- axiom guards for: uniform decay, local uniform continuity and exponential size bound of the one-parameter Weil function (qc_dec, qsQ_locuc, qsQ_norm); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftC

/-! ### W1103

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qcQB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcQB

/-- info: 'TDLean.Constructive.Cx.qc_mm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_mm

/-- info: 'TDLean.Constructive.Cx.qc_uy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_uy

/-- info: 'TDLean.Constructive.Cx.qc_cos_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_cos_bd

/-- info: 'TDLean.Constructive.Cx.qc_zim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_zim

/-- info: 'TDLean.Constructive.Cx.qc_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_dec

/-- info: 'TDLean.Constructive.Cx.qcQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcQ_eq

/-- info: 'TDLean.Constructive.Cx.qc_cIm_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_cIm_norm

/-- info: 'TDLean.Constructive.Cx.qc_ofR_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_ofR_sub

/-- info: 'TDLean.Constructive.Cx.qc_dexp_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_dexp_norm

/-- info: 'TDLean.Constructive.Cx.qc_neg_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_neg_diff

/-- info: 'TDLean.Constructive.Cx.qcE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcE

/-- info: 'TDLean.Constructive.Cx.qc_expd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_expd

/-- info: 'TDLean.Constructive.Cx.qc_pa_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_pa_diff

/-- info: 'TDLean.Constructive.Cx.qc_cos_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_cos_alg

/-- info: 'TDLean.Constructive.Cx.qcW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcW

/-- info: 'TDLean.Constructive.Cx.qcLc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcLc

/-- info: 'TDLean.Constructive.Cx.qc_cos_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_cos_lip

/-- info: 'TDLean.Constructive.Cx.qc_znorm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_znorm

/-- info: 'TDLean.Constructive.Cx.qcN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcN

/-- info: 'TDLean.Constructive.Cx.qcL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcL

/-- info: 'TDLean.Constructive.Cx.qcω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcω

/-- info: 'TDLean.Constructive.Cx.qc_edge_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_edge_diff

/-- info: 'TDLean.Constructive.Cx.qc_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_m1

/-- info: 'TDLean.Constructive.Cx.qc_G_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_G_le

/-- info: 'TDLean.Constructive.Cx.qc_hB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_hB

/-- info: 'TDLean.Constructive.Cx.qc_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_final

/-- info: 'TDLean.Constructive.Cx.qsQ_locuc'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsQ_locuc'

/-- info: 'TDLean.Constructive.Cx.qsQ_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsQ_locuc

/-- info: 'TDLean.Constructive.Cx.qsQ_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsQ_norm
