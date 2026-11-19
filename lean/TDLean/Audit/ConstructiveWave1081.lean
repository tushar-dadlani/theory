/-
  TDLean.Audit.ConstructiveWave1081 -- axiom guards for: the Turán inequalities for n ≥ 2, conditional on a log-concavity hypothesis (JgLC, turan_ge2); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgTur2

/-! ### W1081

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.JgLC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JgLC

/-- info: 'TDLean.Constructive.Cx.jt_negm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_negm_alg

/-- info: 'TDLean.Constructive.Cx.jt_re_negmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_re_negmul

/-- info: 'TDLean.Constructive.Cx.jt_ibpS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_ibpS

/-- info: 'TDLean.Constructive.Cx.jt_BP_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_BP_nonneg

/-- info: 'TDLean.Constructive.Cx.jt_β_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_β_nonneg

/-- info: 'TDLean.Constructive.Cx.jt_re_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_re_sub

/-- info: 'TDLean.Constructive.Cx.jt_tail_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_tail_re

/-- info: 'TDLean.Constructive.Cx.jt_abs_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_abs_split

/-- info: 'TDLean.Constructive.Cx.jt_pert_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pert_alg

/-- info: 'TDLean.Constructive.Cx.jt_pert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pert

/-- info: 'TDLean.Constructive.Cx.jt_T_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_T_alg

/-- info: 'TDLean.Constructive.Cx.jt_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_dbound

/-- info: 'TDLean.Constructive.Cx.jt_le_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_le_of_abs

/-- info: 'TDLean.Constructive.Cx.jt_pen_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pen_alg

/-- info: 'TDLean.Constructive.Cx.jt_penb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_penb

/-- info: 'TDLean.Constructive.Cx.jt_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_fin_alg

/-- info: 'TDLean.Constructive.Cx.jt_fin_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_fin_alg2

/-- info: 'TDLean.Constructive.Cx.jt_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_final

/-- info: 'TDLean.Constructive.Cx.jt_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_half

/-- info: 'TDLean.Constructive.Cx.jt_tail_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_tail_le

/-- info: 'TDLean.Constructive.Cx.jt_cnv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_cnv

/-- info: 'TDLean.Constructive.Cx.turan_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turan_ge2
