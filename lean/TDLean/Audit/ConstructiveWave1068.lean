/-
  TDLean.Audit.ConstructiveWave1068 -- axiom guards for: RH implies every Li coefficient is nonnegative (li_small, rh_li_nonneg); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiSmall

/-! ### W1068

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lsm_pow3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_pow3

/-- info: 'TDLean.Constructive.Cx.lsm_powL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_powL

/-- info: 'TDLean.Constructive.Cx.lsm_powt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_powt

/-- info: 'TDLean.Constructive.Cx.lsm_p1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_p1

/-- info: 'TDLean.Constructive.Cx.lsm_p3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_p3

/-- info: 'TDLean.Constructive.Cx.lsm_hn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_hn

/-- info: 'TDLean.Constructive.Cx.lsm_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_L

/-- info: 'TDLean.Constructive.Cx.lsm_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_t

/-- info: 'TDLean.Constructive.Cx.lsm_k1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_k1

/-- info: 'TDLean.Constructive.Cx.lsm_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_y

/-- info: 'TDLean.Constructive.Cx.lsm_k0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_k0

/-- info: 'TDLean.Constructive.Cx.lsm_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_k

/-- info: 'TDLean.Constructive.Cx.lsm_k'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_k'

/-- info: 'TDLean.Constructive.Cx.lsm_LF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_LF

/-- info: 'TDLean.Constructive.Cx.lsm_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_log

/-- info: 'TDLean.Constructive.Cx.lsm_log'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_log'

/-- info: 'TDLean.Constructive.Cx.lsm_u1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_u1

/-- info: 'TDLean.Constructive.Cx.lsm_u2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_u2

/-- info: 'TDLean.Constructive.Cx.lsm_u3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_u3

/-- info: 'TDLean.Constructive.Cx.lsm_u4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_u4

/-- info: 'TDLean.Constructive.Cx.lsm_nEB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_nEB

/-- info: 'TDLean.Constructive.Cx.lsm_rt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_rt

/-- info: 'TDLean.Constructive.Cx.lsm_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_bot

/-- info: 'TDLean.Constructive.Cx.lsm_frac' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_frac

/-- info: 'TDLean.Constructive.Cx.lsm_eqb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_eqb

/-- info: 'TDLean.Constructive.Cx.lsm_eqr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_eqr

/-- info: 'TDLean.Constructive.Cx.lsm_eqB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_eqB

/-- info: 'TDLean.Constructive.Cx.lsm_absX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_absX

/-- info: 'TDLean.Constructive.Cx.lsm_absY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_absY

/-- info: 'TDLean.Constructive.Cx.lsm_absB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_absB

/-- info: 'TDLean.Constructive.Cx.lsm_Ebot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_Ebot

/-- info: 'TDLean.Constructive.Cx.lsm_Ert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_Ert

/-- info: 'TDLean.Constructive.Cx.lsm_EB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_EB

/-- info: 'TDLean.Constructive.Cx.lsm_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_five

/-- info: 'TDLean.Constructive.Cx.lsm_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_sum

/-- info: 'TDLean.Constructive.Cx.lsm_expQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_expQ

/-- info: 'TDLean.Constructive.Cx.lsm_expy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_expy

/-- info: 'TDLean.Constructive.Cx.lsm_heb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_heb

/-- info: 'TDLean.Constructive.Cx.lsm_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_tree

/-- info: 'TDLean.Constructive.Cx.lsmLq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsmLq

/-- info: 'TDLean.Constructive.Cx.lsm_lnat3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_lnat3

/-- info: 'TDLean.Constructive.Cx.lsm_mq3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_mq3

/-- info: 'TDLean.Constructive.Cx.lsm_lfB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_lfB

/-- info: 'TDLean.Constructive.Cx.lsm_lfC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_lfC

/-- info: 'TDLean.Constructive.Cx.lsm_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lsm_main

/-- info: 'TDLean.Constructive.Cx.li_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_small

/-- info: 'TDLean.Constructive.Cx.rh_li_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_li_nonneg
