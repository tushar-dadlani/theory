/-
  TDLean.Audit.ConstructiveWave809 -- axiom guards for: Θ as a lower Dedekind cut: ZCut, downward closed, open, inhabited below 1/4, and RH ⇔ Θ ≤ 1/2 (rh_iff_zcut); follow-up 6e (a), a reformulation

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaCut

/-! ### W809

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZCut

/-- info: 'TDLean.Constructive.Cx.zcut_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcut_down

/-- info: 'TDLean.Constructive.Cx.zc_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_half

/-- info: 'TDLean.Constructive.Cx.zc_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_lt

/-- info: 'TDLean.Constructive.Cx.zcut_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcut_open

/-- info: 'TDLean.Constructive.Cx.zcut_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcut_quarter

/-- info: 'TDLean.Constructive.Cx.rh_iff_zcut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_zcut
