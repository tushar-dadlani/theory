/-
  TDLean.Audit.ConstructiveWave587 -- axiom guards for: W587: Riemann–Siegel RS3c, the vertical piece converted (complex ring identities by rational evaluation, Ψ(conj u) = conj Ψ(u), the segment identity, Λ₀ = J + conj J' + E₁, Ξ in Riemann–Siegel form).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCE
import TDLean.Constructive.CxRSVert

/-! ### W587: Riemann–Siegel RS3c, the vertical piece converted (complex ring identities by rational evaluation, Ψ(conj u) = conj Ψ(u), the segment identity, Λ₀ = J + conj J' + E₁, Ξ in Riemann–Siegel form)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.CE.eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CE.eqv

/-- info: 'TDLean.Constructive.Cx.Psi_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Psi_conj

/-- info: 'TDLean.Constructive.Cx.seg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_alg

/-- info: 'TDLean.Constructive.Cx.gf_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_alg

/-- info: 'TDLean.Constructive.Cx.seg_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_pt

/-- info: 'TDLean.Constructive.Cx.vpiece_fe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vpiece_fe

/-- info: 'TDLean.Constructive.Cx.Gf_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gf_deriv

/-- info: 'TDLean.Constructive.Cx.Ev1_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ev1_eval

/-- info: 'TDLean.Constructive.Cx.Lz_rot2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_rot2

/-- info: 'TDLean.Constructive.Cx.Xi_line_rot2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_line_rot2

