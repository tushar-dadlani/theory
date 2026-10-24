/-
  TDLean.Audit.ConstructiveWave330 -- axiom guards for: Constructive ladder -- W330: EF9f, the sharp per-box constant.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFSharpBox

/-! ### Constructive ladder -- W330: EF9f, the sharp per-box constant

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.le_RCs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_RCs

/-- info: 'TDLean.Constructive.Cx.edge_hz_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_hz_s

/-- info: 'TDLean.Constructive.Cx.edge_left_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_left_s

/-- info: 'TDLean.Constructive.Cx.zeta_onBd_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_onBd_s

/-- info: 'TDLean.Constructive.Cx.GT_onBdT_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_onBdT_s

/-- info: 'TDLean.Constructive.Cx.wF_bd2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_bd2

/-- info: 'TDLean.Constructive.Cx.box_hlf_bd_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_hlf_bd_s

/-- info: 'TDLean.Constructive.Cx.stack_hlf_bd_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stack_hlf_bd_s
