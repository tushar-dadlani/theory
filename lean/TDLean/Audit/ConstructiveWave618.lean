/-
  TDLean.Audit.ConstructiveWave618 -- axiom guards for: The Gamma factor of xi bounded below above height 2 (W618).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGFLow

/-! ### The Gamma factor of xi bounded below above height 2 (W618)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv2m_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv2m_eqv

/-- info: 'TDLean.Constructive.Cx.im_sub_hf_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sub_hf_ge

/-- info: 'TDLean.Constructive.Cx.GFd_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GFd_low

/-- info: 'TDLean.Constructive.Cx.GmT_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GmT_low

