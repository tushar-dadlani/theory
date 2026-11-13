/-
  TDLean.Audit.ConstructiveWave792 -- axiom guards for: no exact zero right of the critical line gives the Riemann hypothesis (W792), one direction of a
  reformulation: if `(s−1)ζ(s) = 0` is impossible for `Re s ≥ 1/2 + 1/(m+1)` (every `m`), then
  `Cx.RiemannHypothesis` (the apartness form, with rates) holds (`Cx.rh_of_nozero`). The rates are carried in
  from the right: `Cx.holo_local0` (`Cx.holo_alt` on a region with no exact zero), `Cx.nz_local`, `Cx.nz_row`
  (along a row of the grid of `Cx.rh_zfhpU`, from `Re s = 5/2` where `‖(s−1)ζ‖ ≥ 1/12`), `Cx.nz_zfhpU`. The
  hypothesis is not proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoConvDich

/-! ### W792

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.holo_local0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_local0

/-- info: 'TDLean.Constructive.Cx.nz_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nz_local

/-- info: 'TDLean.Constructive.Cx.row_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_step

/-- info: 'TDLean.Constructive.Cx.row_step'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_step'

/-- info: 'TDLean.Constructive.Cx.row_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_near

/-- info: 'TDLean.Constructive.Cx.nz_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nz_row

/-- info: 'TDLean.Constructive.Cx.nz_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nz_zfhpU

/-- info: 'TDLean.Constructive.Cx.rh_of_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_of_nozero
