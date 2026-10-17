/-
  TDLean.Audit.ConstructiveWave54 -- axiom guards for: Constructive ladder -- `η = ζ − 1/(s−1)` is
  differentiable on `Re s ≥ 1/(j+1)`, including at `s = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEtaDeriv

/-! ### Constructive ladder -- the regular part of `ζ` at its pole is differentiable

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.expo_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expo_strip

/-- info: 'TDLean.Constructive.Cx.comb_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.comb_strip

/-- info: 'TDLean.Constructive.Cx.zterm_rem_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zterm_rem_gen

/-- info: 'TDLean.Constructive.Cx.phi_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_rem

/-- info: 'TDLean.Constructive.Cx.phi_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_lip

/-- info: 'TDLean.Constructive.Cx.bracket_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bracket_diff

/-- info: 'TDLean.Constructive.Cx.bracket_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bracket_rem

/-- info: 'TDLean.Constructive.Cx.cterm_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_rem

/-- info: 'TDLean.Constructive.Cx.cD_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cD_bound

/-- info: 'TDLean.Constructive.Cx.etaD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD

/-- info: 'TDLean.Constructive.Cx.etaD_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_spec

/-- info: 'TDLean.Constructive.Cx.etaD_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_eqv

/-- info: 'TDLean.Constructive.Cx.dsum_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_rem

/-- info: 'TDLean.Constructive.Cx.eta_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_rem

/-- info: 'TDLean.Constructive.Cx.eta_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_hasDeriv
