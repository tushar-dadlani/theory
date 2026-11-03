/-
  TDLean.Audit.ConstructiveWave676 -- axiom guards for: the functional equation continued left of the critical strip,
  ξ(w) = w π^{−w}Γ₃(w)·(2w−1)ζ_E(2w) on Re w < 0 (identity theorem along a chain of discs from Re w = 1/4) (W676).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFELeft

/-! ### `Cx.H_holo`, `Cx.H_strip`, `Cx.H_zero` (W676)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.holo_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_dbl

/-- info: 'TDLean.Constructive.Cx.GamL3_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL3_eq

/-- info: 'TDLean.Constructive.Cx.H_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_holo

/-- info: 'TDLean.Constructive.Cx.H_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_resp

/-- info: 'TDLean.Constructive.Cx.H_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_strip

/-- info: 'TDLean.Constructive.Cx.pint_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pint_step

/-- info: 'TDLean.Constructive.Cx.H_zero_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_zero_grid

/-- info: 'TDLean.Constructive.Cx.H_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_zero

/-- info: 'TDLean.Constructive.Cx.q_floor512' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_floor512
