/-
  TDLean.Audit.ConstructiveWave430 -- axiom guards for: W430: G' = -(eta + E) G under a power saving.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiODE

/-! ### W430: G' = -(eta + E) G under a power saving

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pF_resp

/-- info: 'TDLean.Constructive.Cx.pF_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pF_holo

/-- info: 'TDLean.Constructive.Cx.pf_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pf_alg

/-- info: 'TDLean.Constructive.Cx.pF_zero_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pF_zero_right

/-- info: 'TDLean.Constructive.Cx.start_zeroP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_zeroP

/-- info: 'TDLean.Constructive.Cx.psi_G_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_G_identity

