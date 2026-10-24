/-
  TDLean.Audit.ConstructiveWave323 -- axiom guards for: Constructive ladder -- W323: EF8a, |Gamma| along horizontal lines grows like Gamma on the real axis.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamRatio

/-! ### Constructive ladder -- W323: EF8a, |Gamma| along horizontal lines grows like Gamma on the real axis

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.term_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_le

/-- info: 'TDLean.Constructive.Cx.gn_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gn_le

/-- info: 'TDLean.Constructive.Cx.lim4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lim4

/-- info: 'TDLean.Constructive.Cx.gam_hratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_hratio
