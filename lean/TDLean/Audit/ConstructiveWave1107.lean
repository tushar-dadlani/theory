/-
  TDLean.Audit.ConstructiveWave1107 -- axiom guards for: a lower bound for ξ on the box [1/4,3/4]×[−2,2] and the rectangle Cauchy identity for the moment integrand (qy_low, qy_cauchy); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftB

/-! ### W1107

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qyR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyR

/-- info: 'TDLean.Constructive.Cx.qyR_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyR_bd

/-- info: 'TDLean.Constructive.Cx.qyC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyC

/-- info: 'TDLean.Constructive.Cx.qy_qC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_qC

/-- info: 'TDLean.Constructive.Cx.qy_qC9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_qC9

/-- info: 'TDLean.Constructive.Cx.qy_le_of_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_le_of_sub

/-- info: 'TDLean.Constructive.Cx.qy_neg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_neg_le

/-- info: 'TDLean.Constructive.Cx.qy_sub_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_sub_ge

/-- info: 'TDLean.Constructive.Cx.qy_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_low

/-- info: 'TDLean.Constructive.Cx.qyIdE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyIdE

/-- info: 'TDLean.Constructive.Cx.qyAffE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyAffE

/-- info: 'TDLean.Constructive.Cx.HoloR.qycst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.qycst

/-- info: 'TDLean.Constructive.Cx.HoloR.qyadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.qyadd

/-- info: 'TDLean.Constructive.Cx.qy_kbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_kbd

/-- info: 'TDLean.Constructive.Cx.HoloR.qykinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.qykinv

/-- info: 'TDLean.Constructive.Cx.HoloR.qypw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.qypw

/-- info: 'TDLean.Constructive.Cx.qyA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyA

/-- info: 'TDLean.Constructive.Cx.qyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyB

/-- info: 'TDLean.Constructive.Cx.qyP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyP

/-- info: 'TDLean.Constructive.Cx.qyPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyPhi

/-- info: 'TDLean.Constructive.Cx.qy_nq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_nq

/-- info: 'TDLean.Constructive.Cx.qy_re_aff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_re_aff

/-- info: 'TDLean.Constructive.Cx.qy_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_lin_le

/-- info: 'TDLean.Constructive.Cx.qy_lin_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_lin_ge

/-- info: 'TDLean.Constructive.Cx.qy_lowA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_lowA

/-- info: 'TDLean.Constructive.Cx.qy_lowB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_lowB

/-- info: 'TDLean.Constructive.Cx.qyPH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyPH

/-- info: 'TDLean.Constructive.Cx.qyH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qyH

/-- info: 'TDLean.Constructive.Cx.qy_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qy_cauchy
