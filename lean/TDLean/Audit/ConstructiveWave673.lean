/-
  TDLean.Audit.ConstructiveWave673 -- axiom guards for: the finite Euler–Maclaurin approximants E_M of (s − 1)ζ_E are
  differentiable on ‖s‖ ≤ S at any Re s, and satisfy the Cauchy formula (W673).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMHolo

/-! ### `Cx.emterm_totH`, `Cx.EMf_totH`, `Cx.EMf_cif` (W673)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hasD_of_rem2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasD_of_rem2

/-- info: 'TDLean.Constructive.Cx.npow_rem_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_rem_ball

/-- info: 'TDLean.Constructive.Cx.npowAt_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npowAt_hasD

/-- info: 'TDLean.Constructive.Cx.bracket_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bracket_hasD

/-- info: 'TDLean.Constructive.Cx.emterm_totH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_totH

/-- info: 'TDLean.Constructive.Cx.EMf_totH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMf_totH

/-- info: 'TDLean.Constructive.Cx.EMf_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMf_resp

/-- info: 'TDLean.Constructive.Cx.EMfD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMfD_resp

/-- info: 'TDLean.Constructive.Cx.EMf_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EMf_cif
