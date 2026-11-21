/-
  TDLean.Audit.ConstructiveWave1161 -- axiom guards for: the window decomposition: only prime powers with |log n − u| < 2 contribute (cw_prime_hi, cw_prime_lo, qSh_window); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinSum

/-! ### W1161

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gsum_resp5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsum_resp5

/-- info: 'TDLean.Constructive.Cx.cw_ge_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_ge_shift

/-- info: 'TDLean.Constructive.Cx.cw_le_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_le_shift

/-- info: 'TDLean.Constructive.Cx.gspl_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gspl_hi

/-- info: 'TDLean.Constructive.Cx.gspl_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gspl_lo

/-- info: 'TDLean.Constructive.Cx.cw_prime_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_prime_zero

/-- info: 'TDLean.Constructive.Cx.cw_prime_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_prime_hi

/-- info: 'TDLean.Constructive.Cx.cw_prime_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_prime_lo

/-- info: 'TDLean.Constructive.Cx.winW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.winW

/-- info: 'TDLean.Constructive.Cx.fullW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fullW

/-- info: 'TDLean.Constructive.Cx.archW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.archW

/-- info: 'TDLean.Constructive.Cx.cw_dsum_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_dsum_re

/-- info: 'TDLean.Constructive.Cx.cw_full_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_full_split

/-- info: 'TDLean.Constructive.Cx.cw_full_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_full_zero

/-- info: 'TDLean.Constructive.Cx.cw_qsh_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cw_qsh_split

/-- info: 'TDLean.Constructive.Cx.qSh_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSh_window

/-- info: 'TDLean.Constructive.Cx.win_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_cover
