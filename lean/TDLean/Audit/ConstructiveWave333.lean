/-
  TDLean.Audit.ConstructiveWave333 -- axiom guards for: Constructive ladder -- W333: EF10b, the far roots' part of p'/p by Landau's lemma.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFarLogd

/-! ### Constructive ladder -- W333: EF10b, the far roots' part of p'/p by Landau's lemma

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.geo_kern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geo_kern

/-- info: 'TDLean.Constructive.Cx.fLk_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fLk_split

/-- info: 'TDLean.Constructive.Cx.fLt_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fLt_bd

/-- info: 'TDLean.Constructive.Cx.far_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_logd
