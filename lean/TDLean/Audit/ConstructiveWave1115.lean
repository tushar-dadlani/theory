/-
  TDLean.Audit.ConstructiveWave1115 -- axiom guards for: the geometric sum of the moment kernels and the line part of the local identity (qv_pt, qvPhi, qv_line); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftD

/-! ### W1115

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qvθ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvθ

/-- info: 'TDLean.Constructive.Cx.qvθ_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvθ_nonneg

/-- info: 'TDLean.Constructive.Cx.qvθ_le1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvθ_le1

/-- info: 'TDLean.Constructive.Cx.qv_nsq_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_nsq_pow

/-- info: 'TDLean.Constructive.Cx.qv_norm_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_norm_pow

/-- info: 'TDLean.Constructive.Cx.qv_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_ratio

/-- info: 'TDLean.Constructive.Cx.qv_pw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_pw_bd

/-- info: 'TDLean.Constructive.Cx.qv_pow_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_pow_eq

/-- info: 'TDLean.Constructive.Cx.qv_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_geo

/-- info: 'TDLean.Constructive.Cx.qv_solve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_solve

/-- info: 'TDLean.Constructive.Cx.qv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_alg

/-- info: 'TDLean.Constructive.Cx.qvI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvI

/-- info: 'TDLean.Constructive.Cx.qvJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvJ

/-- info: 'TDLean.Constructive.Cx.qvK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvK

/-- info: 'TDLean.Constructive.Cx.qvD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvD

/-- info: 'TDLean.Constructive.Cx.qv_zim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_zim

/-- info: 'TDLean.Constructive.Cx.qv_reI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_reI

/-- info: 'TDLean.Constructive.Cx.qv_reJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_reJ

/-- info: 'TDLean.Constructive.Cx.qv_lowI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_lowI

/-- info: 'TDLean.Constructive.Cx.qv_lowJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_lowJ

/-- info: 'TDLean.Constructive.Cx.qv_ck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_ck

/-- info: 'TDLean.Constructive.Cx.qv_kA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_kA

/-- info: 'TDLean.Constructive.Cx.qv_kB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_kB

/-- info: 'TDLean.Constructive.Cx.qv_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_term

/-- info: 'TDLean.Constructive.Cx.qv_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_sum

/-- info: 'TDLean.Constructive.Cx.qv_kI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_kI

/-- info: 'TDLean.Constructive.Cx.qv_kJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_kJ

/-- info: 'TDLean.Constructive.Cx.qv_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_pt

/-- info: 'TDLean.Constructive.Cx.qv_Idiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Idiff

/-- info: 'TDLean.Constructive.Cx.qv_Jdiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Jdiff

/-- info: 'TDLean.Constructive.Cx.qv_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_three

/-- info: 'TDLean.Constructive.Cx.qv_rbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_rbd

/-- info: 'TDLean.Constructive.Cx.qv_cz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_cz

/-- info: 'TDLean.Constructive.Cx.qvB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvB

/-- info: 'TDLean.Constructive.Cx.qv_Ibd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Ibd

/-- info: 'TDLean.Constructive.Cx.qv_Jbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Jbd

/-- info: 'TDLean.Constructive.Cx.qv_two_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_two_inv

/-- info: 'TDLean.Constructive.Cx.qv_kern_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_kern_loc

/-- info: 'TDLean.Constructive.Cx.qv_Kloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Kloc

/-- info: 'TDLean.Constructive.Cx.qv_Kbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Kbd

/-- info: 'TDLean.Constructive.Cx.qv_G0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_G0

/-- info: 'TDLean.Constructive.Cx.qv_GKloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_GKloc

/-- info: 'TDLean.Constructive.Cx.qv_GKdec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_GKdec

/-- info: 'TDLean.Constructive.Cx.qvPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvPhi

/-- info: 'TDLean.Constructive.Cx.qv_Floc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Floc

/-- info: 'TDLean.Constructive.Cx.qv_Fdec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Fdec

/-- info: 'TDLean.Constructive.Cx.qv_sum_lint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_sum_lint

/-- info: 'TDLean.Constructive.Cx.qv_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_factor

/-- info: 'TDLean.Constructive.Cx.qvC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qvC

/-- info: 'TDLean.Constructive.Cx.qv_C_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_C_pt

/-- info: 'TDLean.Constructive.Cx.qv_Dloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Dloc

/-- info: 'TDLean.Constructive.Cx.qv_Ddec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_Ddec

/-- info: 'TDLean.Constructive.Cx.qv_lint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_lint

/-- info: 'TDLean.Constructive.Cx.qv_half_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_half_neg

/-- info: 'TDLean.Constructive.Cx.qv_D_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_D_bd

/-- info: 'TDLean.Constructive.Cx.qv_tail_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_tail_pt

/-- info: 'TDLean.Constructive.Cx.qv_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qv_line
