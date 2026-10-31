/-
  TDLean.Audit.ConstructiveWave624 -- axiom guards for: the right side for the Gamma factor and xi minus G as delta log zeta (W624).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamRight

/-! ### the right side for the Gamma factor and xi minus G as delta log zeta (W624)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sub_back_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_back_alg

/-- info: 'TDLean.Constructive.Cx.gm_xi_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_xi_ratio

/-- info: 'TDLean.Constructive.Cx.gf_rgt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_rgt

/-- info: 'TDLean.Constructive.Cx.rgt_xi_sub_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_xi_sub_g

/-- info: 'TDLean.Constructive.Cx.rgt_im_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_im_small

