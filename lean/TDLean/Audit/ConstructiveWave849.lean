/-
  TDLean.Audit.ConstructiveWave849 -- axiom guards for: the Ihara zeta from walk counts and its trace certificate: Newton identities for all m from finitely many checks (tz_newton); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTraceZeta

/-! ### W849

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tzGet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGet

/-- info: 'TDLean.Constructive.Cx.tzS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzS

/-- info: 'TDLean.Constructive.Cx.tzL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzL

/-- info: 'TDLean.Constructive.Cx.tzS_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzS_congr

/-- info: 'TDLean.Constructive.Cx.tzL_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzL_congr

/-- info: 'TDLean.Constructive.Cx.tzL_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzL_zero

/-- info: 'TDLean.Constructive.Cx.tzS_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzS_zero

/-- info: 'TDLean.Constructive.Cx.tzL_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzL_swap

/-- info: 'TDLean.Constructive.Cx.tzS_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzS_swap

/-- info: 'TDLean.Constructive.Cx.tzL_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzL_mul

/-- info: 'TDLean.Constructive.Cx.tzS_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzS_mul

/-- info: 'TDLean.Constructive.Cx.tzVsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzVsum

/-- info: 'TDLean.Constructive.Cx.tzMulB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzMulB

/-- info: 'TDLean.Constructive.Cx.tzUnitC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzUnitC

/-- info: 'TDLean.Constructive.Cx.tzGen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGen

/-- info: 'TDLean.Constructive.Cx.tzAddD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzAddD

/-- info: 'TDLean.Constructive.Cx.tzEnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzEnt

/-- info: 'TDLean.Constructive.Cx.tzPw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzPw

/-- info: 'TDLean.Constructive.Cx.tzTr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzTr

/-- info: 'TDLean.Constructive.Cx.tzN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzN

/-- info: 'TDLean.Constructive.Cx.tzH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzH

/-- info: 'TDLean.Constructive.Cx.zpAdd_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpAdd_get

/-- info: 'TDLean.Constructive.Cx.tzVsum_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzVsum_get

/-- info: 'TDLean.Constructive.Cx.tzGet_map_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGet_map_nil

/-- info: 'TDLean.Constructive.Cx.tz_ent_mulB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_ent_mulB

/-- info: 'TDLean.Constructive.Cx.tzUnitC_get' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzUnitC_get

/-- info: 'TDLean.Constructive.Cx.tzGen_get' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGen_get

/-- info: 'TDLean.Constructive.Cx.tz_ent_addD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_ent_addD

/-- info: 'TDLean.Constructive.Cx.tzGet_nil_rows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGet_nil_rows

/-- info: 'TDLean.Constructive.Cx.tzGet_out' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGet_out

/-- info: 'TDLean.Constructive.Cx.tz_ent_pw0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_ent_pw0

/-- info: 'TDLean.Constructive.Cx.tz_H_ent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_H_ent

/-- info: 'TDLean.Constructive.Cx.tz_H_tr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_H_tr

/-- info: 'TDLean.Constructive.Cx.tz_N0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_N0

/-- info: 'TDLean.Constructive.Cx.tzAllZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzAllZero

/-- info: 'TDLean.Constructive.Cx.tzAllZero_ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzAllZero_ent

/-- info: 'TDLean.Constructive.Cx.tzLoop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzLoop

/-- info: 'TDLean.Constructive.Cx.tzChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzChk

/-- info: 'TDLean.Constructive.Cx.tzLoop_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzLoop_sound

/-- info: 'TDLean.Constructive.Cx.tzGet_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzGet_len

/-- info: 'TDLean.Constructive.Cx.tz_newton_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_newton_of

/-- info: 'TDLean.Constructive.Cx.tz_newton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tz_newton

/-- info: 'TDLean.Constructive.Cx.tzSeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzSeg

/-- info: 'TDLean.Constructive.Cx.tzSeg_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzSeg_sound

/-- info: 'TDLean.Constructive.Cx.tzRun_glue' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tzRun_glue
