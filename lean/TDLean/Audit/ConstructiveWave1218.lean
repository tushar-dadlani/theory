/-
  TDLean.Audit.ConstructiveWave1218 -- axiom guards for: the N-step cosine series converges to H_t at rate 1/N (dbn_rad_conv); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNRw

/-! ### W1218

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbr_tm_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_tm_mul

/-- info: 'TDLean.Constructive.Cx.dbRr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr

/-- info: 'TDLean.Constructive.Cx.dbRr_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_nonneg

/-- info: 'TDLean.Constructive.Cx.dbRr_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_up

/-- info: 'TDLean.Constructive.Cx.dbRr_P' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_P

/-- info: 'TDLean.Constructive.Cx.dbRr_low_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_low_q

/-- info: 'TDLean.Constructive.Cx.dbRr_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_lo

/-- info: 'TDLean.Constructive.Cx.dbRw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw

/-- info: 'TDLean.Constructive.Cx.dbRw_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw_pow

/-- info: 'TDLean.Constructive.Cx.dbRw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw_bd

/-- info: 'TDLean.Constructive.Cx.dbRw_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw_sub

/-- info: 'TDLean.Constructive.Cx.dbRr_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRr_abs

/-- info: 'TDLean.Constructive.Cx.dbRw_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw_q

/-- info: 'TDLean.Constructive.Cx.dbRw_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbRw_close

/-- info: 'TDLean.Constructive.Cx.dbn_rad_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_rad_conv
