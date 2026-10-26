/-
  TDLean.Audit.ConstructiveWave442 -- axiom guards for: W442 RH pointwise iff uniform.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHUniform

/-! ### W442 RH pointwise iff uniform

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fin_max2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin_max2

/-- info: 'TDLean.Constructive.Cx.grid1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid1

/-- info: 'TDLean.Constructive.Cx.right_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_low

/-- info: 'TDLean.Constructive.Cx.rh_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_zfhpU

/-- info: 'TDLean.Constructive.Cx.rh_rhU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_rhU

/-- info: 'TDLean.Constructive.Cx.rh_iff_rhU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_rhU

/-- info: 'TDLean.Constructive.Cx.rh_iff_mertensHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_mertensHalf

/-- info: 'TDLean.Constructive.Cx.rh_iff_psaving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_psaving

/-- info: 'TDLean.Constructive.Cx.rh_lindelof'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_lindelof'

