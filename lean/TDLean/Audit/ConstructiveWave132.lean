/-
  TDLean.Audit.ConstructiveWave132 -- axiom guards for: Constructive ladder --
  the Gaussian under imaginary shifts.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGaussShift

/-! ### Constructive ladder -- `∫ e^{−a(u+ib)²} = ∫ e^{−au²}`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gF_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gF_lip

/-- info: 'TDLean.Constructive.Cx.gauss_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_rect

/-- info: 'TDLean.Constructive.Cx.vert_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vert_bound

/-- info: 'TDLean.Constructive.Cx.gHl_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHl_locuc

/-- info: 'TDLean.Constructive.Cx.gHl_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHl_tdecay

/-- info: 'TDLean.Constructive.Cx.vexp_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vexp_small

/-- info: 'TDLean.Constructive.Cx.gauss_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_shift
