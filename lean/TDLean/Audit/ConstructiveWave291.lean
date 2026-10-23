/-
  TDLean.Audit.ConstructiveWave291 -- axiom guards for: Constructive ladder -- W291: the model of (s-1)zeta through a zero, and the Cauchy bound on its derivative error.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeroModel

/-! ### Constructive ladder -- W291: the model of (s-1)zeta through a zero, and the Cauchy bound on its derivative error

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.subw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subw_alg

/-- info: 'TDLean.Constructive.Cx.subw_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.subw_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.pq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pq_alg

/-- info: 'TDLean.Constructive.Cx.gh_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gh_alg

/-- info: 'TDLean.Constructive.Cx.xrc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xrc_alg

/-- info: 'TDLean.Constructive.Cx.zm_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zm_shift

/-- info: 'TDLean.Constructive.Cx.polyc_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polyc_hasDeriv

/-- info: 'TDLean.Constructive.Cx.polyc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polyc_bd

/-- info: 'TDLean.Constructive.Cx.H_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_der

/-- info: 'TDLean.Constructive.Cx.Kn_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kn_bd

/-- info: 'TDLean.Constructive.Cx.normKn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normKn

/-- info: 'TDLean.Constructive.Cx.sumbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumbd

/-- info: 'TDLean.Constructive.Cx.model_deriv_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.model_deriv_err

