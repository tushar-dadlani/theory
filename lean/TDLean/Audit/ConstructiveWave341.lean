/-
  TDLean.Audit.ConstructiveWave341 -- axiom guards for: Constructive ladder -- W341: EF10j, G'/G bounded on the pigeonhole line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogdL

/-! ### Constructive ladder -- W341: EF10j, G'/G bounded on the pigeonhole line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logd_lowL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_lowL

/-- info: 'TDLean.Constructive.Cx.norm_mul_lowR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_lowR

/-- info: 'TDLean.Constructive.Cx.qLL_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qLL_ge
