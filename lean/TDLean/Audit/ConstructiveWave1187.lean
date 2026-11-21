/-
  TDLean.Audit.ConstructiveWave1187 -- axiom guards for: no zeros right of θ ⇒ q(u) ≪ e^{(θ+ε−1/2)u}, and the equivalence on [1/2, 3/4) (nozero_qgrowth, qgrowth_iff_nozero); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvF

/-! ### W1187

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wc_q6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_q6

/-- info: 'TDLean.Constructive.Cx.wc_q3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_q3

/-- info: 'TDLean.Constructive.Cx.wc_q1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_q1

/-- info: 'TDLean.Constructive.Cx.wc_thS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_thS

/-- info: 'TDLean.Constructive.Cx.wc_choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_choose

/-- info: 'TDLean.Constructive.Cx.nozero_qgrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nozero_qgrowth

/-- info: 'TDLean.Constructive.Cx.nozero_half_qgrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nozero_half_qgrowth

/-- info: 'TDLean.Constructive.Cx.qgrowth_iff_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrowth_iff_nozero
