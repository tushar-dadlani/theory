/-
  TDLean.Audit.ConstructiveWave46 -- axiom guards for: Constructive ladder -- power series with
  a finite radius on `ℂ`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRadius

/-! ### Constructive ladder -- `Σ aₙ zⁿ` for `‖aₙ‖ ≤ B` on `‖z‖ ≤ m/(m+1)`; the geometric series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.qpw_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qpw_decay

/-- info: 'TDLean.Constructive.qpw_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qpw_small

/-- info: 'TDLean.Constructive.rad_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.rad_err

/-- info: 'TDLean.Constructive.Cx.pow_bound_rad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_bound_rad

/-- info: 'TDLean.Constructive.Cx.rad_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad_tail

/-- info: 'TDLean.Constructive.Cx.rad_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad_close

/-- info: 'TDLean.Constructive.Cx.psumR_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumR_spec

/-- info: 'TDLean.Constructive.Cx.psumR_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumR_respects

/-- info: 'TDLean.Constructive.Cx.geo_partial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geo_partial

/-- info: 'TDLean.Constructive.Cx.geom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geom
