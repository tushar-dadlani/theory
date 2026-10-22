/-
  TDLean.Audit.ConstructiveWave279 -- axiom guards for: Constructive ladder --
  a certified zero of zeta on the critical line, 0 <= t <= 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXi15Zero

/-- info: 'TDLean.Constructive.Cx.exp_lo_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lo_step

/-- info: 'TDLean.Constructive.Cx.exp_hi_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_hi_step

/-- info: 'TDLean.Constructive.Cx.cos_lo_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_lo_step

/-- info: 'TDLean.Constructive.Cx.cos_hi_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_hi_step

/-- info: 'TDLean.Constructive.Cx.expEnc_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expEnc_spec

/-- info: 'TDLean.Constructive.Cx.negLo_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negLo_spec

/-- info: 'TDLean.Constructive.Cx.negHi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negHi_spec

/-- info: 'TDLean.Constructive.Cx.y_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.y_bounds

/-- info: 'TDLean.Constructive.Cx.P_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P_bounds

/-- info: 'TDLean.Constructive.Cx.cos_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_bounds

/-- info: 'TDLean.Constructive.Cx.Re_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Re_lo

/-- info: 'TDLean.Constructive.Cx.F_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_bd

/-- info: 'TDLean.Constructive.Cx.rem_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem_c

/-- info: 'TDLean.Constructive.Cx.piece_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_lo

/-- info: 'TDLean.Constructive.Cx.run_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.run_lo

/-- info: 'TDLean.Constructive.Cx.glue15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glue15

/-- info: 'TDLean.Constructive.Cx.piece_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_grid

/-- info: 'TDLean.Constructive.Cx.blk15_0_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_0_lo

/-- info: 'TDLean.Constructive.Cx.blk15_1_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_1_lo

/-- info: 'TDLean.Constructive.Cx.blk15_2_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_2_lo

/-- info: 'TDLean.Constructive.Cx.blk15_3_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_3_lo

/-- info: 'TDLean.Constructive.Cx.blk15_4_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_4_lo

/-- info: 'TDLean.Constructive.Cx.blk15_5_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_5_lo

/-- info: 'TDLean.Constructive.Cx.blk15_6_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_6_lo

/-- info: 'TDLean.Constructive.Cx.blk15_7_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_7_lo

/-- info: 'TDLean.Constructive.Cx.blk15_8_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_8_lo

/-- info: 'TDLean.Constructive.Cx.blk15_9_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk15_9_lo

/-- info: 'TDLean.Constructive.Cx.int15_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int15_lo

/-- info: 'TDLean.Constructive.Cx.Iw15_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw15_re

/-- info: 'TDLean.Constructive.Cx.RXi15_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi15_nonpos

/-- info: 'TDLean.Constructive.Cx.zeta15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta15

/-- info: 'TDLean.Constructive.Cx.zeta_zero_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_15
