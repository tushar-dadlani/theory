/-
  TDLean.Audit.ConstructiveWave240 -- axiom guards for: Constructive ladder --
  master parameter choice for the zeta budget

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudgetNat

/-- info: 'TDLean.Constructive.Cx.blen_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_pos

/-- info: 'TDLean.Constructive.Cx.blen_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_le

/-- info: 'TDLean.Constructive.Cx.tpoly_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tpoly_length

/-- info: 'TDLean.Constructive.Cx.gpoly_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpoly_length

/-- info: 'TDLean.Constructive.Cx.bpX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpX

/-- info: 'TDLean.Constructive.Cx.bpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpb

/-- info: 'TDLean.Constructive.Cx.bpB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpB

/-- info: 'TDLean.Constructive.Cx.bpL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpL1

/-- info: 'TDLean.Constructive.Cx.bpA0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA0

/-- info: 'TDLean.Constructive.Cx.bpC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpC

/-- info: 'TDLean.Constructive.Cx.bE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bE

/-- info: 'TDLean.Constructive.Cx.bpα' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpα

/-- info: 'TDLean.Constructive.Cx.bpβ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpβ

/-- info: 'TDLean.Constructive.Cx.bpa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpa

/-- info: 'TDLean.Constructive.Cx.bpb'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpb'

/-- info: 'TDLean.Constructive.Cx.bpm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpm

/-- info: 'TDLean.Constructive.Cx.bpL0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpL0

/-- info: 'TDLean.Constructive.Cx.bpA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA

/-- info: 'TDLean.Constructive.Cx.bpr1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpr1

/-- info: 'TDLean.Constructive.Cx.bpr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpr

/-- info: 'TDLean.Constructive.Cx.bpN0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpN0

/-- info: 'TDLean.Constructive.Cx.bpD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpD

/-- info: 'TDLean.Constructive.Cx.bpw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpw

/-- info: 'TDLean.Constructive.Cx.bpK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpK

/-- info: 'TDLean.Constructive.Cx.bpKη' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpKη

/-- info: 'TDLean.Constructive.Cx.bpk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpk

/-- info: 'TDLean.Constructive.Cx.E1_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E1_pos

/-- info: 'TDLean.Constructive.Cx.bpA0_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA0_pos

/-- info: 'TDLean.Constructive.Cx.bpA_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_eq

/-- info: 'TDLean.Constructive.Cx.bpA_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_pos

/-- info: 'TDLean.Constructive.Cx.bpA_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_succ

/-- info: 'TDLean.Constructive.Cx.bpB_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpB_succ

/-- info: 'TDLean.Constructive.Cx.bp_hB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hB

/-- info: 'TDLean.Constructive.Cx.bp_hlam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hlam

/-- info: 'TDLean.Constructive.Cx.bp_hdom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hdom

/-- info: 'TDLean.Constructive.Cx.bp_hge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hge

/-- info: 'TDLean.Constructive.Cx.bE_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bE_spec

/-- info: 'TDLean.Constructive.Cx.mul_pow_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_pow_le

/-- info: 'TDLean.Constructive.Cx.key_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.key_gen

/-- info: 'TDLean.Constructive.Cx.bp_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_key

/-- info: 'TDLean.Constructive.Cx.bp_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_r

/-- info: 'TDLean.Constructive.Cx.bp_hr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hr

/-- info: 'TDLean.Constructive.Cx.bp_hr1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hr1

/-- info: 'TDLean.Constructive.Cx.bp_hN0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hN0

/-- info: 'TDLean.Constructive.Cx.bp_hD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hD

/-- info: 'TDLean.Constructive.Cx.hD2_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hD2_gen

/-- info: 'TDLean.Constructive.Cx.bp_hD2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hD2

/-- info: 'TDLean.Constructive.Cx.bp_hT5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hT5

/-- info: 'TDLean.Constructive.Cx.bp_hk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hk

/-- info: 'TDLean.Constructive.Cx.bp_hKη' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hKη

/-- info: 'TDLean.Constructive.Cx.lin_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_pow

/-- info: 'TDLean.Constructive.Cx.bp_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_len

/-- info: 'TDLean.Constructive.Cx.bp_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_lin

/-- info: 'TDLean.Constructive.Cx.bp_hM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hM

/-- info: 'TDLean.Constructive.Cx.bp_hK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hK

/-- info: 'TDLean.Constructive.Cx.bp_hKw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hKw

/-- info: 'TDLean.Constructive.Cx.bp_hw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bp_hw
