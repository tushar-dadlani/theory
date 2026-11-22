/-
  TDLean.Audit.ConstructiveWave1248 -- axiom guards for: integer kernel vectors for fewer equations than unknowns (int_kernel, cons_of); Move 20 axis B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudKer

/-! ### W1248

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.idot' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot

/-- info: 'TDLean.Constructive.Cx.idot_nil_r' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_nil_r

/-- info: 'TDLean.Constructive.Cx.idot_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_scale

/-- info: 'TDLean.Constructive.Cx.icomb2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icomb2

/-- info: 'TDLean.Constructive.Cx.icomb2_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icomb2_len

/-- info: 'TDLean.Constructive.Cx.idot_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_comb

/-- info: 'TDLean.Constructive.Cx.isq_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isq_nn

/-- info: 'TDLean.Constructive.Cx.idot_self_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_self_nonneg

/-- info: 'TDLean.Constructive.Cx.idot_head' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_head

/-- info: 'TDLean.Constructive.Cx.ielim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ielim

/-- info: 'TDLean.Constructive.Cx.idot_replicate0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_replicate0

/-- info: 'TDLean.Constructive.Cx.pivot_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pivot_split

/-- info: 'TDLean.Constructive.Cx.int_kernel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_kernel

/-- info: 'TDLean.Constructive.Cx.icomb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icomb

/-- info: 'TDLean.Constructive.Cx.icomb_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icomb_len

/-- info: 'TDLean.Constructive.Cx.idot_icomb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.idot_icomb
