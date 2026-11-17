/-
  TDLean.Audit.ConstructiveWave874 -- axiom guards for: under RH, |ξ| is bounded below off the critical line on bounded sets, and the test weight is nearly nonnegative near it (tfW_near, rh_xi_right, rh_xi_off); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHOff

/-! ### W874

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ωT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωT

/-- info: 'TDLean.Constructive.Cx.line_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_pt

/-- info: 'TDLean.Constructive.Cx.tfW_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_near

/-- info: 'TDLean.Constructive.Cx.Xi_halfW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_halfW

/-- info: 'TDLean.Constructive.Cx.norm_hf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_hf_eq

/-- info: 'TDLean.Constructive.Cx.ωh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωh

/-- info: 'TDLean.Constructive.Cx.xi_near_hf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_near_hf

/-- info: 'TDLean.Constructive.Cx.xi_far_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_bd

/-- info: 'TDLean.Constructive.Cx.rh_xi_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xi_right

/-- info: 'TDLean.Constructive.Cx.refl_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_re_ge

/-- info: 'TDLean.Constructive.Cx.right_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_re_ge

/-- info: 'TDLean.Constructive.Cx.rh_xi_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xi_off
