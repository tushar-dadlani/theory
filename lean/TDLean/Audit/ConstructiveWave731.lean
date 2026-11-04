/-
  TDLean.Audit.ConstructiveWave731 -- axiom guards for: the side-centred model against ζ on the segment (W731).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZDomH

/-! ### W731

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.err17_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.err17_q

/-- info: 'TDLean.Constructive.Cx.zs1_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zs1_sq

/-- info: 'TDLean.Constructive.Cx.normSq_eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_eta

/-- info: 'TDLean.Constructive.Cx.zHt_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zHt_lo

/-- info: 'TDLean.Constructive.Cx.zHt_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zHt_hi

/-- info: 'TDLean.Constructive.Cx.zptH_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zptH_eqv

/-- info: 'TDLean.Constructive.Cx.tH_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tH_box

/-- info: 'TDLean.Constructive.Cx.zG_modelH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zG_modelH

/-- info: 'TDLean.Constructive.Cx.zdomH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zdomH

/-- info: 'TDLean.Constructive.Cx.zsepH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsepH
