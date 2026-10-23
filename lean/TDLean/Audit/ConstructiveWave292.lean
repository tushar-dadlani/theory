/-
  TDLean.Audit.ConstructiveWave292 -- axiom guards for: Constructive ladder -- W292: the sum over the model's roots in Landau's lemma.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRootSum

/-! ### Constructive ladder -- W292: the sum over the model's roots in Landau's lemma

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.conjw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conjw_alg

/-- info: 'TDLean.Constructive.Cx.re_inv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_inv_nonneg

/-- info: 'TDLean.Constructive.Cx.norm_invW_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_invW_le

/-- info: 'TDLean.Constructive.Cx.dsq_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsq_normSq

/-- info: 'TDLean.Constructive.Cx.mm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mm_inv

/-- info: 'TDLean.Constructive.Cx.wsum_re_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_re_lower

