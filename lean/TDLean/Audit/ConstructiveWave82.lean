/-
  TDLean.Audit.ConstructiveWave82 -- axiom guards for: Constructive ladder --
  the Cauchy integral formula and the Taylor expansion of holomorphic functions.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTaylorRep

/-! ### Constructive ladder -- `∮ dw/(w − z) = 2πi`; `∮ F/(w − z) = 2πi F(z)`;
Taylor expansion with a rate

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_le_c2pi_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_c2pi_mul

/-- info: 'TDLean.Constructive.Cx.tcoef_one_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_one_zero

/-- info: 'TDLean.Constructive.Cx.tcoef_one_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcoef_one_succ

/-- info: 'TDLean.Constructive.Cx.esum_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_one

/-- info: 'TDLean.Constructive.Cx.cR_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cR_small

/-- info: 'TDLean.Constructive.Cx.circ_inv_2pii' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_inv_2pii

/-- info: 'TDLean.Constructive.Cx.civ_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.civ_norm

/-- info: 'TDLean.Constructive.Cx.uc_one_civ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_one_civ

/-- info: 'TDLean.Constructive.Cx.uc_A1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_A1

/-- info: 'TDLean.Constructive.Cx.uc_Gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_Gt

/-- info: 'TDLean.Constructive.Cx.cauchy_formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_formula

/-- info: 'TDLean.Constructive.Cx.taylor_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.taylor_rep
