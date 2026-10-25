/-
  TDLean.Audit.ConstructiveWave382 -- axiom guards for: Constructive ladder -- W382: M(x) = O(x^(1/2+eps)) implies the Riemann hypothesis.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHMertens

/-! ### Constructive ladder -- W382: M(x) = O(x^(1/2+eps)) implies the Riemann hypothesis

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.re_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_split

/-- info: 'TDLean.Constructive.Cx.zetaC_inv_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_inv_G

/-- info: 'TDLean.Constructive.Cx.left_G_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_G_low

/-- info: 'TDLean.Constructive.Cx.zfhp_rhU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhp_rhU

/-- info: 'TDLean.Constructive.Cx.mertensHalf_rhU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertensHalf_rhU

/-- info: 'TDLean.Constructive.Cx.mertensHalf_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertensHalf_rh

