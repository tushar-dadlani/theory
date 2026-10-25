/-
  TDLean.Audit.ConstructiveWave394 -- axiom guards for: Constructive ladder -- W394: step 2a, |G'| <= (K1 + LTn(T))|G| on the cover.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogDeriv

/-! ### Constructive ladder -- W394: step 2a, |G'| <= (K1 + LTn(T))|G| on the cover

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta1D_conj_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1D_conj_norm

/-- info: 'TDLean.Constructive.Cx.zeta_ld_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_ld_gen

/-- info: 'TDLean.Constructive.Cx.ld_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_upper

/-- info: 'TDLean.Constructive.Cx.ld_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_lower

/-- info: 'TDLean.Constructive.Cx.zeta_ld_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_ld_cover

