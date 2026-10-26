/-
  TDLean.Audit.ConstructiveWave491 -- axiom guards for: A6 complete (Selberg): S(eps) << eta, Titchmarsh Lemma 16.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSbound

/-! ### A6 complete (Selberg): S(eps) << eta, Titchmarsh Lemma 16

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Seps_le0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Seps_le0

/-- info: 'TDLean.Constructive.Cx.Seps_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Seps_le

