/-
  TDLean.Audit.ConstructiveWave531 -- axiom guards for: int_{-S}^{S}|k|^2 split into dyadic halves (Selberg D31).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDsplit

/-! ### int_{-S}^{S}|k|^2 split into dyadic halves (Selberg D31)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.clM_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clM_id

/-- info: 'TDLean.Constructive.Cx.D_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_split

