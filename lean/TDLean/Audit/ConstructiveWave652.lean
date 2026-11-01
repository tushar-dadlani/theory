/-
  TDLean.Audit.ConstructiveWave652 -- axiom guards for: the sharp logarithm near 1 and the Stirling threshold
  Z₀ = 48 (W652).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLog1pSharp
import TDLean.Constructive.CxGamAll

/-! ### the sharp logarithm near 1 (W652)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.log_le_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_le_abs_sub

/-- info: 'TDLean.Constructive.R.exp_neg4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_neg4_le

/-- info: 'TDLean.Constructive.R.abs_log_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_log_le4

/-- info: 'TDLean.Constructive.Cx.log_near1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_near1

/-- info: 'TDLean.Constructive.Cx.log1p_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log1p_sharp

/-- info: 'TDLean.Constructive.Cx.log_shift5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_shift5

/-- info: 'TDLean.Constructive.Cx.rS_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rS_bound

/-- info: 'TDLean.Constructive.Cx.gam_low_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_low_all
