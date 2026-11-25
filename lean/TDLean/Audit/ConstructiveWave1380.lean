/-
  TDLean.Audit.ConstructiveWave1380 -- axiom guards for: Uniform lower bound for Lambda on the edges.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl12

/-! ### Uniform lower bound for Lambda on the edges

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gaJLu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaJLu

/-- info: 'TDLean.Constructive.Cx.lamE_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_low

/-- info: 'TDLean.Constructive.Cx.lamOE_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamOE_low

/-- info: 'TDLean.Constructive.Cx.lamE_low_rt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_low_rt

/-- info: 'TDLean.Constructive.Cx.lamE_low_lf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_low_lf

/-- info: 'TDLean.Constructive.Cx.lamOE_low_rt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamOE_low_rt

/-- info: 'TDLean.Constructive.Cx.lamOE_low_lf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamOE_low_lf

/-- info: 'TDLean.Constructive.Cx.bdlow_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdlow_lam

/-- info: 'TDLean.Constructive.Cx.bdlow_lamO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdlow_lamO

