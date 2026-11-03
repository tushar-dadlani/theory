/-
  TDLean.Audit.ConstructiveWave677 -- axiom guards for: Γ(b) ≥ 1/(2e_B(5)+1) for real b > 0, and |(s−1)ζ_E(s)| bounded
  left of the strip by the continued functional equation (W677).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFELeftBd

/-! ### `Cx.gam_real_low`, `Cx.fe_ident`, `Cx.E_left_core` (W677)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gam_real_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_real_low

/-- info: 'TDLean.Constructive.Cx.gR0_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR0_re_ge

/-- info: 'TDLean.Constructive.Cx.fe_core_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_core_R

/-- info: 'TDLean.Constructive.Cx.fe_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_ident

/-- info: 'TDLean.Constructive.Cx.E_left_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E_left_core

/-- info: 'TDLean.Constructive.Cx.EzE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EzE_holo

/-- info: 'TDLean.Constructive.Cx.ER_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ER_close

/-- info: 'TDLean.Constructive.Cx.H_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_zero
