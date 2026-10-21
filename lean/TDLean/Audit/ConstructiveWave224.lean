/-
  TDLean.Audit.ConstructiveWave224 -- axiom guards for: Constructive ladder --
  a maximum principle for polynomials

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMaxPrinc

/-- info: 'TDLean.Constructive.Cx.coef_extract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_extract

/-- info: 'TDLean.Constructive.Cx.normSq_ωpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ωpow

/-- info: 'TDLean.Constructive.Cx.normSq_mqM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_mqM

/-- info: 'TDLean.Constructive.Cx.coef_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_bd

/-- info: 'TDLean.Constructive.Cx.max_princ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.max_princ
