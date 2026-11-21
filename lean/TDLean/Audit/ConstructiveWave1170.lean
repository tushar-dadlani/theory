/-
  TDLean.Audit.ConstructiveWave1170 -- axiom guards for: growth of the Weil function bounds the real parts of the zeros: q ≪ e^{(θ−1/2)u} ⇒ no zero with Re s > θ, for rational θ in [1/2, 3/4) (qgrowth_zerofree, qgrowth_theta, window_zerofree); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaW

/-! ### W1170

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tw_alpha' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_alpha

/-- info: 'TDLean.Constructive.Cx.twgr_noXi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgr_noXi

/-- info: 'TDLean.Constructive.Cx.twgr_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgr_nozero

/-- info: 'TDLean.Constructive.Cx.QGrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QGrowth

/-- info: 'TDLean.Constructive.Cx.tw_hq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_hq

/-- info: 'TDLean.Constructive.Cx.tw_d0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_d0

/-- info: 'TDLean.Constructive.Cx.tw_qsh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw_qsh

/-- info: 'TDLean.Constructive.Cx.qgrowth_zerofree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrowth_zerofree

/-- info: 'TDLean.Constructive.Cx.qgrowth_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrowth_theta

/-- info: 'TDLean.Constructive.Cx.qgrowth_half_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrowth_half_rh

/-- info: 'TDLean.Constructive.Cx.WinGrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WinGrowth

/-- info: 'TDLean.Constructive.Cx.window_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.window_growth

/-- info: 'TDLean.Constructive.Cx.window_zerofree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.window_zerofree
