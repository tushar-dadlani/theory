/-
  TDLean.Audit.ConstructiveWave1275 -- axiom guards for: RH ⇔ the mean square of q grows subexponentially (rh_iff_window_L2); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2F

/-! ### W1275

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wlEx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlEx

/-- info: 'TDLean.Constructive.Cx.wlG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlG

/-- info: 'TDLean.Constructive.Cx.wlEx_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlEx_zero

/-- info: 'TDLean.Constructive.Cx.wlEx_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlEx_succ

/-- info: 'TDLean.Constructive.Cx.wlG_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlG_id

/-- info: 'TDLean.Constructive.Cx.wlG_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlG_nonneg

/-- info: 'TDLean.Constructive.Cx.wl_expneg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_expneg_le

/-- info: 'TDLean.Constructive.Cx.wlG_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlG_bd

/-- info: 'TDLean.Constructive.Cx.wlU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlU

/-- info: 'TDLean.Constructive.Cx.q2W_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2W_re_nonneg

/-- info: 'TDLean.Constructive.Cx.wl_piece_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_piece_mono

/-- info: 'TDLean.Constructive.Cx.wl_piece_L2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_piece_L2

/-- info: 'TDLean.Constructive.Cx.wl_exp_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_exp_comb

/-- info: 'TDLean.Constructive.Cx.wl_piece_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_piece_bd

/-- info: 'TDLean.Constructive.Cx.wl_dsum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_dsum_bd

/-- info: 'TDLean.Constructive.Cx.L2growth_L2w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2growth_L2w

/-- info: 'TDLean.Constructive.Cx.rh_iff_window_L2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_window_L2
