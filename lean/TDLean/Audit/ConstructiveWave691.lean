/-
  TDLean.Audit.ConstructiveWave691 -- axiom guards for: |xi| lower bounds on the boundary of a wide Turing
  rectangle, and the criterion with them discharged (W691).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiLowWide

/-! ### `Cx.xi_low_wide`, `Cx.turing_certify_wide` (W691)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pw_quarter_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_quarter_ge

/-- info: 'TDLean.Constructive.Cx.expE_lowN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expE_lowN

/-- info: 'TDLean.Constructive.Cx.xi_low_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_W

/-- info: 'TDLean.Constructive.Cx.half_sub_x1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_sub_x1

/-- info: 'TDLean.Constructive.Cx.right_lowW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_lowW

/-- info: 'TDLean.Constructive.Cx.left_lowW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_lowW

/-- info: 'TDLean.Constructive.Cx.top_lowW_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_lowW_pt

/-- info: 'TDLean.Constructive.Cx.ballW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ballW

/-- info: 'TDLean.Constructive.Cx.top_lowW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_lowW

/-- info: 'TDLean.Constructive.Cx.rLow_bdW' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rLow_bdW

/-- info: 'TDLean.Constructive.Cx.rRgt0_bd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rRgt0_bd

/-- info: 'TDLean.Constructive.Cx.xi_low_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_wide

/-- info: 'TDLean.Constructive.Cx.turing_certify_wide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_wide
