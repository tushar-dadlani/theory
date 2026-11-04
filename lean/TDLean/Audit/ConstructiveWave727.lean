/-
  TDLean.Audit.ConstructiveWave727 -- axiom guards for: the Poisson-Jensen side bound (sharp Turing sides 10) (W727).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPJSide

/-! ### W727

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.esum_ofR_re_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_ofR_re_mul

/-- info: 'TDLean.Constructive.Cx.poisson_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poisson_const

/-- info: 'TDLean.Constructive.Cx.outer_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.outer_lam

/-- info: 'TDLean.Constructive.Cx.ns_zero_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_zero_sub

/-- info: 'TDLean.Constructive.Cx.outer0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.outer0

/-- info: 'TDLean.Constructive.Cx.inner0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner0

/-- info: 'TDLean.Constructive.Cx.sumRho_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumRho_nonneg

/-- info: 'TDLean.Constructive.Cx.pj_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_Lam

/-- info: 'TDLean.Constructive.Cx.pj_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_P

/-- info: 'TDLean.Constructive.Cx.pj_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_side
