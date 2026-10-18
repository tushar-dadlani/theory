/-
  TDLean.Audit.ConstructiveWave91 -- axiom guards for: Constructive ladder --
  R is differentiable on Re s > 1/2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRDeriv

/-! ### Constructive ladder -- the termwise derivative of R with a quadratic remainder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.term_rem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_rem_alg

/-- info: 'TDLean.Constructive.Cx.hqx_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hqx_le

/-- info: 'TDLean.Constructive.Cx.term_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_rem

/-- info: 'TDLean.Constructive.Cx.termD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.termD_bd

/-- info: 'TDLean.Constructive.Cx.rThD_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rThD_bound

/-- info: 'TDLean.Constructive.Cx.rTh_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rTh_rem

/-- info: 'TDLean.Constructive.Cx.RhD_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RhD_spec

/-- info: 'TDLean.Constructive.Cx.rsum_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsum_rem

/-- info: 'TDLean.Constructive.Cx.Rh_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rh_rem

/-- info: 'TDLean.Constructive.Cx.Rh_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rh_hasDeriv
