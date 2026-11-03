/-
  TDLean.Audit.ConstructiveWave674 -- axiom guards for: Weierstrass for the Cauchy formula (cif_limit), and (s − 1)ζ_E
  holomorphic on every box of the Euler–Maclaurin region, left of the critical strip included (W674).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaEHolo

/-! ### `Cx.cif_limit`, `Cx.zE_cif`, `Cx.zE_holo` (W674)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uc_of_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_of_approx

/-- info: 'TDLean.Constructive.Cx.cif_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cif_limit

/-- info: 'TDLean.Constructive.Cx.EzE_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EzE_approx

/-- info: 'TDLean.Constructive.Cx.EzE_approx1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EzE_approx1

/-- info: 'TDLean.Constructive.Cx.zE_happ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_happ

/-- info: 'TDLean.Constructive.Cx.zE_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_cif

/-- info: 'TDLean.Constructive.Cx.zE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_holo

/-- info: 'TDLean.Constructive.Cx.zEtot_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zEtot_eqv

/-- info: 'TDLean.Constructive.Cx.EMf_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMf_cif

/-- info: 'TDLean.Constructive.Cx.EMf_totH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMf_totH
