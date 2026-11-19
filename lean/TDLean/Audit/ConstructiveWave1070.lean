/-
  TDLean.Audit.ConstructiveWave1070 -- axiom guards for: the Taylor coefficients γ(n) of 8ξ(½+z) from theta moments, with a series bound (jgam, jg_ser, jb_bd); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgDef

/-! ### W1070

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jq

/-- info: 'TDLean.Constructive.Cx.jM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jM

/-- info: 'TDLean.Constructive.Cx.jP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jP

/-- info: 'TDLean.Constructive.Cx.jb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jb

/-- info: 'TDLean.Constructive.Cx.jgam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgam

/-- info: 'TDLean.Constructive.Cx.jg_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_pow2

/-- info: 'TDLean.Constructive.Cx.jg_negsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_negsq

/-- info: 'TDLean.Constructive.Cx.jg_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_even

/-- info: 'TDLean.Constructive.Cx.jg_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_odd

/-- info: 'TDLean.Constructive.Cx.jg_add0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_add0

/-- info: 'TDLean.Constructive.Cx.jg_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_pair

/-- info: 'TDLean.Constructive.Cx.jg_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_arg

/-- info: 'TDLean.Constructive.Cx.jg_coefG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_coefG

/-- info: 'TDLean.Constructive.Cx.jg_coefP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_coefP

/-- info: 'TDLean.Constructive.Cx.jK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jK

/-- info: 'TDLean.Constructive.Cx.jg_lz_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_lz_ser

/-- info: 'TDLean.Constructive.Cx.jg_b0G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_b0G

/-- info: 'TDLean.Constructive.Cx.jg_bSG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_bSG

/-- info: 'TDLean.Constructive.Cx.jg_b0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_b0

/-- info: 'TDLean.Constructive.Cx.jg_bS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_bS

/-- info: 'TDLean.Constructive.Cx.jg_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_part

/-- info: 'TDLean.Constructive.Cx.jg_xi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_xi_alg

/-- info: 'TDLean.Constructive.Cx.jgC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgC

/-- info: 'TDLean.Constructive.Cx.jg_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_one_le

/-- info: 'TDLean.Constructive.Cx.jg_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_ser

/-- info: 'TDLean.Constructive.Cx.jg_q8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_q8

/-- info: 'TDLean.Constructive.Cx.jg_absx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_absx

/-- info: 'TDLean.Constructive.Cx.jP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jP_bd

/-- info: 'TDLean.Constructive.Cx.jbA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jbA

/-- info: 'TDLean.Constructive.Cx.jg_mq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_mq_le

/-- info: 'TDLean.Constructive.Cx.jg_nle0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nle0

/-- info: 'TDLean.Constructive.Cx.jg_nle1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_nle1

/-- info: 'TDLean.Constructive.Cx.jg_q0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_q0

/-- info: 'TDLean.Constructive.Cx.jg_q1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_q1

/-- info: 'TDLean.Constructive.Cx.jb_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jb_bd
