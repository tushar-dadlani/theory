/-
  TDLean.Audit.ConstructiveWave1043 -- axiom guards for: Taylor series of the theta integral with a geometric remainder (ls_iw_ser); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiSer

/-! ### W1043

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lsK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsK

/-- info: 'TDLean.Constructive.Cx.ls_rdecay_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_rdecay_dsum

/-- info: 'TDLean.Constructive.Cx.ls_HInt_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_HInt_dsum

/-- info: 'TDLean.Constructive.Cx.ls_pq_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_pq_nonneg

/-- info: 'TDLean.Constructive.Cx.ls_pw_mulQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_pw_mulQ

/-- info: 'TDLean.Constructive.Cx.ls_pq_inv2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_pq_inv2

/-- info: 'TDLean.Constructive.Cx.ls_pw_fact2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_pw_fact2

/-- info: 'TDLean.Constructive.Cx.lsC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsC

/-- info: 'TDLean.Constructive.Cx.lsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsF

/-- info: 'TDLean.Constructive.Cx.lsF_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsF_rdecay

/-- info: 'TDLean.Constructive.Cx.ls_pow_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_pow_ofR

/-- info: 'TDLean.Constructive.Cx.ls_alg4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_alg4

/-- info: 'TDLean.Constructive.Cx.ls_addmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_addmul

/-- info: 'TDLean.Constructive.Cx.ls_submul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_submul

/-- info: 'TDLean.Constructive.Cx.ls_term_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_term_eq

/-- info: 'TDLean.Constructive.Cx.ls_psum_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_psum_mul

/-- info: 'TDLean.Constructive.Cx.ls_dsum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_dsum_eq

/-- info: 'TDLean.Constructive.Cx.ls_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_three

/-- info: 'TDLean.Constructive.Cx.ls_rem_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_rem_pt

/-- info: 'TDLean.Constructive.Cx.ls_iw_ser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ls_iw_ser
