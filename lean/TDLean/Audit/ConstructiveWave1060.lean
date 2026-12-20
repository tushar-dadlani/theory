/-
  TDLean.Audit.ConstructiveWave1060 -- axiom guards for: under RH, each piece of the contour has almost nonnegative imaginary part (li_piece_rh); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiPiece

/-! ### W1060

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lp_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_re_alg

/-- info: 'TDLean.Constructive.Cx.lp_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_split

/-- info: 'TDLean.Constructive.Cx.lp_pmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_pmul

/-- info: 'TDLean.Constructive.Cx.lp_q0_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_q0_norm

/-- info: 'TDLean.Constructive.Cx.lp_q0_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_q0_ball

/-- info: 'TDLean.Constructive.Cx.lp_re_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_re_lb

/-- info: 'TDLean.Constructive.Cx.li_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_read

/-- info: 'TDLean.Constructive.Cx.lp_far8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_far8

/-- info: 'TDLean.Constructive.Cx.lpBW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpBW

/-- info: 'TDLean.Constructive.Cx.lp_W_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_W_bd

/-- info: 'TDLean.Constructive.Cx.lpDD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpDD

/-- info: 'TDLean.Constructive.Cx.lp_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_q

/-- info: 'TDLean.Constructive.Cx.lp_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lp_read

/-- info: 'TDLean.Constructive.Cx.lpLc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpLc

/-- info: 'TDLean.Constructive.Cx.li_piece_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_piece_rh
