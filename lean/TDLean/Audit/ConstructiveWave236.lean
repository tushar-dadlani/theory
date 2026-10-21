/-
  TDLean.Audit.ConstructiveWave236 -- axiom guards for: Constructive ladder --
  averaged height in the line lower bound

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaAvg

/-- info: 'TDLean.Constructive.Cx.prodLin_im_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_im_low

/-- info: 'TDLean.Constructive.Cx.poly_lineA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_lineA

/-- info: 'TDLean.Constructive.Cx.zeta_belowA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_belowA
