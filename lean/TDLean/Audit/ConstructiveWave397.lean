/-
  TDLean.Audit.ConstructiveWave397 -- axiom guards for: Constructive ladder -- W397: each Dirichlet term of psi through the kernel 1/s.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPerron1T

/-! ### Constructive ladder -- W397: each Dirichlet term of psi through the kernel 1/s

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lnat_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_add

/-- info: 'TDLean.Constructive.Cx.ℓh_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ℓh_pos

/-- info: 'TDLean.Constructive.Cx.ℓh_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ℓh_neg

/-- info: 'TDLean.Constructive.Cx.efar_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.efar_pos

/-- info: 'TDLean.Constructive.Cx.efar_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.efar_neg

/-- info: 'TDLean.Constructive.Cx.q_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_err

/-- info: 'TDLean.Constructive.Cx.term1_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term1_bd

