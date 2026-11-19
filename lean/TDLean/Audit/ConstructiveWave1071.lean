/-
  TDLean.Audit.ConstructiveWave1071 -- axiom guards for: algebra for Jensen polynomials (jt_bd, jg_mono_fac); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgAlg

/-! ### W1071

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jg_bin_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_bin_rec

/-- info: 'TDLean.Constructive.Cx.jt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt

/-- info: 'TDLean.Constructive.Cx.jt_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_nonneg

/-- info: 'TDLean.Constructive.Cx.jt_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_rec

/-- info: 'TDLean.Constructive.Cx.jt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_step

/-- info: 'TDLean.Constructive.Cx.jg_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq

/-- info: 'TDLean.Constructive.Cx.jt_le_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_le_alg

/-- info: 'TDLean.Constructive.Cx.jt_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_bd

/-- info: 'TDLean.Constructive.Cx.jg_nsq_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nsq_id

/-- info: 'TDLean.Constructive.Cx.jg_mono_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_mono_fac

/-- info: 'TDLean.Constructive.Cx.jgPL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgPL

/-- info: 'TDLean.Constructive.Cx.jg_prod_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_prod_mono

/-- info: 'TDLean.Constructive.Cx.jgL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgL

/-- info: 'TDLean.Constructive.Cx.jgL_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgL_length

/-- info: 'TDLean.Constructive.Cx.jgL_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgL_lead

/-- info: 'TDLean.Constructive.Cx.jg_dsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_dsum_shift

/-- info: 'TDLean.Constructive.Cx.jgL_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgL_eval
