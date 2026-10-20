/-
  TDLean.Audit.ConstructiveWave184 -- axiom guards for: Constructive ladder --
  monic polynomial approximation of holomorphic functions

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyApprox

/-- info: 'TDLean.Constructive.Cx.pa1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa1

/-- info: 'TDLean.Constructive.Cx.pa2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa2

/-- info: 'TDLean.Constructive.Cx.pa3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa3

/-- info: 'TDLean.Constructive.Cx.pa4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pa4

/-- info: 'TDLean.Constructive.Cx.peval_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_snoc

/-- info: 'TDLean.Constructive.Cx.pcoef_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_snoc

/-- info: 'TDLean.Constructive.Cx.tlist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tlist

/-- info: 'TDLean.Constructive.Cx.tlist_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tlist_length

/-- info: 'TDLean.Constructive.Cx.peval_tlist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_tlist

/-- info: 'TDLean.Constructive.Cx.mpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mpoly

/-- info: 'TDLean.Constructive.Cx.mpoly_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mpoly_length

/-- info: 'TDLean.Constructive.Cx.mpoly_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mpoly_lead

/-- info: 'TDLean.Constructive.Cx.eta_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_k

/-- info: 'TDLean.Constructive.Cx.peval_mpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_mpoly

/-- info: 'TDLean.Constructive.Cx.poly_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_approx
