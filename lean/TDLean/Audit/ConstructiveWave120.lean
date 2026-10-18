/-
  TDLean.Audit.ConstructiveWave120 -- axiom guards for: Constructive ladder --
  zeta is O(log^2 t)-Lipschitz along horizontal segments.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLip

/-! ### Constructive ladder -- the shift bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sum_harm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_harm_bd

/-- info: 'TDLean.Constructive.Cx.exp_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_gap

/-- info: 'TDLean.Constructive.Cx.npow_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_shift

/-- info: 'TDLean.Constructive.Cx.inv_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_sub

/-- info: 'TDLean.Constructive.Cx.tail_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_small

/-- info: 'TDLean.Constructive.Cx.zeta_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_shift
