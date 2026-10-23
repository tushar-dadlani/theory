/-
  TDLean.Audit.ConstructiveWave309 -- axiom guards for: Constructive ladder -- W309: explicit formula EF6a-b, the functional equation as a lower bound and |zeta| on the four edges of a box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFRefl
import TDLean.Constructive.CxEFEdge

/-! ### Constructive ladder -- W309: explicit formula EF6a-b, the functional equation as a lower bound and |zeta| on the four edges of a box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Gam_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_le

/-- info: 'TDLean.Constructive.Cx.exp_lpi_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lpi_up

/-- info: 'TDLean.Constructive.Cx.refl_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_eqv

/-- info: 'TDLean.Constructive.Cx.refl_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_low

/-- info: 'TDLean.Constructive.Cx.HLine.cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HLine.cj

/-- info: 'TDLean.Constructive.Cx.edge_hz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_hz

/-- info: 'TDLean.Constructive.Cx.edge_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_left

/-- info: 'TDLean.Constructive.Cx.zeta_onBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_onBd
