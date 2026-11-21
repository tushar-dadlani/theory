/-
  TDLean.Audit.ConstructiveWave1186 -- axiom guards for: the arithmetic side grows at most like e^{(2a−1/2)u} when the contour can be shifted to Re w = a (wc_arith_bd); Move 18 Θ converse

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvE

/-! ### W1186

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wcR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcR

/-- info: 'TDLean.Constructive.Cx.wcR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcR_bd

/-- info: 'TDLean.Constructive.Cx.wcH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcH

/-- info: 'TDLean.Constructive.Cx.wc_rint_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_rint_alg

/-- info: 'TDLean.Constructive.Cx.wc_bot_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_bot_pt

/-- info: 'TDLean.Constructive.Cx.wc_top_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_top_pt

/-- info: 'TDLean.Constructive.Cx.wc_wfh_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_wfh_inv

/-- info: 'TDLean.Constructive.Cx.wc_right_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_right_eq

/-- info: 'TDLean.Constructive.Cx.wc_L5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_L5

/-- info: 'TDLean.Constructive.Cx.wc_left_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_left_pt

/-- info: 'TDLean.Constructive.Cx.wc_left_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_left_int

/-- info: 'TDLean.Constructive.Cx.wc_cI_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_cI_norm

/-- info: 'TDLean.Constructive.Cx.wc_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_fin_alg

/-- info: 'TDLean.Constructive.Cx.wc_hab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_hab

/-- info: 'TDLean.Constructive.Cx.wc_horiz_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_horiz_bd

/-- info: 'TDLean.Constructive.Cx.wc_arith_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_arith_bd
