/-
  TDLean.Audit.ConstructiveWave1067 -- axiom guards for: from the contour bound to Li positivity (rh_li_nonneg_of, rh_iff_li_of); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRHD

/-! ### W1067

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.li_nonneg_of_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_nonneg_of_small

/-- info: 'TDLean.Constructive.Cx.rh_li_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_li_nonneg_of

/-- info: 'TDLean.Constructive.Cx.rh_iff_li_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_li_of
