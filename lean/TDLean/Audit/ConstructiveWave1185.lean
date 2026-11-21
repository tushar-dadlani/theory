/-
  TDLean.Audit.ConstructiveWave1185 -- axiom guards for: line bounds for the shifted weight (wc_cos_bd, wc_qadm_line, wc_line_int); Move 18 Θ converse

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvD

/-! ### W1185

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wc_exp_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_exp_part

/-- info: 'TDLean.Constructive.Cx.wc_cos_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_cos_bd

/-- info: 'TDLean.Constructive.Cx.wc_wz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_wz

/-- info: 'TDLean.Constructive.Cx.wc_adW_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_adW_dec

/-- info: 'TDLean.Constructive.Cx.wc_qadm_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_qadm_line

/-- info: 'TDLean.Constructive.Cx.wc_dy_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dy_q

/-- info: 'TDLean.Constructive.Cx.wc_dy_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dy_mono

/-- info: 'TDLean.Constructive.Cx.wc_dy_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dy_le4

/-- info: 'TDLean.Constructive.Cx.wc_dyad2_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dyad2_piece

/-- info: 'TDLean.Constructive.Cx.wc_dyad2_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dyad2_pos

/-- info: 'TDLean.Constructive.Cx.wc_dyad2_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_dyad2_neg

/-- info: 'TDLean.Constructive.Cx.wc_inv_p2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_inv_p2

/-- info: 'TDLean.Constructive.Cx.wc_line_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_line_int
