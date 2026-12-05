/-
  TDLean.Audit.CxEllSpecialWave1 -- axiom guards for the two special theta values at `τ = i`
  (`Cx.ell_eps`: `θ₂(0) = θ₄(0)`; `Cx.ell_kappa`: `π θ₃''(0) = −θ₃(0)`) (CxEllSpecial) --
  exactly `[propext, Quot.sound]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEllSpecial

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ell_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_eps

/-- info: 'TDLean.Constructive.Cx.ell_kappa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_kappa

/-- info: 'TDLean.Constructive.Cx.elsp_th2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elsp_th2

/-- info: 'TDLean.Constructive.Cx.elsp_th4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elsp_th4
