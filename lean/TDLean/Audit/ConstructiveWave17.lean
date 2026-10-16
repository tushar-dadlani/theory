/-
  TDLean.Audit.ConstructiveWave17 -- axiom guards for: Constructive ladder -- FTC on a positive
  domain; `∫ 1/x = log`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.FTCPos

/-! ### Constructive ladder -- FTC on `x ≥ 1/(c+1)`; `∫ₐᵇ 1/x = log b − log a`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.pt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pt_ge

/-- info: 'TDLean.Constructive.R.ftc_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftc_pos

/-- info: 'TDLean.Constructive.R.logC_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logC_respects

/-- info: 'TDLean.Constructive.R.integral_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_inv

/-- info: 'TDLean.Constructive.R.invC_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.invC_lip

/-- info: 'TDLean.Constructive.R.invC_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.invC_ucOn

/-- info: 'TDLean.Constructive.R.integral_inv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_inv_eq

/-- info: 'TDLean.Constructive.R.HasDerivOnR.ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivOnR.ucOn
