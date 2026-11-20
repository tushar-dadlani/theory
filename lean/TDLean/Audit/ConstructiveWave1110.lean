/-
  TDLean.Audit.ConstructiveWave1110 -- axiom guards for: the damped integrand (C − q)e^{−cu} and its Taylor bound (qoF, qo_pt); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftN

/-! ### W1110

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qoF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qoF

/-- info: 'TDLean.Constructive.Cx.qo_F_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_F_bd

/-- info: 'TDLean.Constructive.Cx.qo_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_loc

/-- info: 'TDLean.Constructive.Cx.qo_negofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_negofR

/-- info: 'TDLean.Constructive.Cx.qo_mF_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_mF_real

/-- info: 'TDLean.Constructive.Cx.qo_re_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_re_gen

/-- info: 'TDLean.Constructive.Cx.qo_re_oF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_re_oF

/-- info: 'TDLean.Constructive.Cx.qo_re_tF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_re_tF

/-- info: 'TDLean.Constructive.Cx.qo_tq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_tq

/-- info: 'TDLean.Constructive.Cx.qo_tp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_tp

/-- info: 'TDLean.Constructive.Cx.qo_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_term

/-- info: 'TDLean.Constructive.Cx.qo_gsum_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_gsum_re

/-- info: 'TDLean.Constructive.Cx.qo_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_core

/-- info: 'TDLean.Constructive.Cx.qo_exp_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_exp_split

/-- info: 'TDLean.Constructive.Cx.qo_exp3_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_exp3_le

/-- info: 'TDLean.Constructive.Cx.qo_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_pt
