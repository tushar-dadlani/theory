/-
  TDLean.Audit.ConstructiveWave122 -- axiom guards for: Constructive ladder --
  term-by-term differentiation of series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTermwise

/-! ### Constructive ladder -- term-by-term differentiation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dsum_le_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_le_real

/-- info: 'TDLean.Constructive.Cx.dsum_le_real'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_le_real'

/-- info: 'TDLean.Constructive.Cx.series_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.series_rem

/-- info: 'TDLean.Constructive.Cx.series_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.series_hasDeriv
