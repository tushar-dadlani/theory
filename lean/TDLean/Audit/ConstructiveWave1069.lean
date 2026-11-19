/-
  TDLean.Audit.ConstructiveWave1069 -- axiom guards for: Li s criterion: RH ⇔ λ_n ≥ 0 for every n ≥ 1 (rh_iff_li); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiCrit

/-! ### W1069

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rh_iff_li' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_li
