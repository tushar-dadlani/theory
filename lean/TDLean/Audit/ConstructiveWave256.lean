/-
  TDLean.Audit.ConstructiveWave256 -- axiom guards for: Constructive ladder --
  Gamma bounded below on vertical lines at all heights

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamShift

/-- info: 'TDLean.Constructive.Cx.shN_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shN_re_ge

/-- info: 'TDLean.Constructive.Cx.norm_shN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_shN_le

/-- info: 'TDLean.Constructive.Cx.gam_pp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_pp

/-- info: 'TDLean.Constructive.Cx.Pp_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp_norm_le

/-- info: 'TDLean.Constructive.Cx.kg_arith' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kg_arith

/-- info: 'TDLean.Constructive.Cx.norm_shN_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_shN_ge

/-- info: 'TDLean.Constructive.Cx.normSq_le_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_le_P

/-- info: 'TDLean.Constructive.Cx.gam_shift_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_shift_low
