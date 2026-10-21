/-
  TDLean.Audit.ConstructiveWave214 -- axiom guards for: Constructive ladder --
  Taylor polynomial of a finite Dirichlet sum

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTaylorSum

/-- info: 'TDLean.Constructive.Cx.ts0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts0_alg

/-- info: 'TDLean.Constructive.Cx.ts1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts1_alg

/-- info: 'TDLean.Constructive.Cx.ts2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts2_alg

/-- info: 'TDLean.Constructive.Cx.ts3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts3_alg

/-- info: 'TDLean.Constructive.Cx.ts4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ts4_alg

/-- info: 'TDLean.Constructive.Cx.tpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tpoly

/-- info: 'TDLean.Constructive.Cx.esum_psum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_psum

/-- info: 'TDLean.Constructive.Cx.peval_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_term

/-- info: 'TDLean.Constructive.Cx.peval_tpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_tpoly

/-- info: 'TDLean.Constructive.Cx.npow_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_split

/-- info: 'TDLean.Constructive.Cx.tpoly_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tpoly_err
