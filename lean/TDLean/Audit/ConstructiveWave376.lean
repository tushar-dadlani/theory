/-
  TDLean.Audit.ConstructiveWave376 -- axiom guards for: Constructive ladder -- W376: M(X) = O(X exp(-c sqrt(log X))), explicit.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUMu

/-! ### Constructive ladder -- W376: M(X) = O(X exp(-c sqrt(log X))), explicit

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uTotP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uTotP_bd

/-- info: 'TDLean.Constructive.Cx.contour_valUP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contour_valUP

/-- info: 'TDLean.Constructive.Cx.mu1_boundP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_boundP

/-- info: 'TDLean.Constructive.Cx.mu1_paramU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_paramU

/-- info: 'TDLean.Constructive.Cx.mu1_rateU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_rateU

/-- info: 'TDLean.Constructive.Cx.mu_rateU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_rateU

/-- info: 'TDLean.Constructive.Cx.mu_XU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_XU

/-- info: 'TDLean.Constructive.Cx.mertens_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_sqrt

