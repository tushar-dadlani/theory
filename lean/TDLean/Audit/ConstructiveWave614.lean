/-
  TDLean.Audit.ConstructiveWave614 -- axiom guards for: Littlewood lemma in first-moment form (W614).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideVRe

/-! ### Littlewood lemma in first-moment form (W614)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wF1cI_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF1cI_re

/-- info: 'TDLean.Constructive.Cx.sideV_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideV_re

/-- info: 'TDLean.Constructive.Cx.corner_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.corner_eqv

/-- info: 'TDLean.Constructive.Cx.wind1_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_re

